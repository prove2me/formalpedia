-- Prove2me | solution 1 for BoundedRandDistortion.lemma_5_2_lifted_bound
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:32:43.487807+00:00
-- url     : https://prove2.me/submissions/03192ec3-f8ae-4792-8435-c04fffbdb6e5

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau

open BoundedRandDistortion
open scoped Classical

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm


private theorem vf_mono {V : Type*} [Fintype V] {P Q : V → Prop} (h : ∀ v, P v → Q v) :
    voterFrac V P ≤ voterFrac V Q := by
  classical
  unfold voterFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v (Finset.mem_filter.mp hv).2⟩

private theorem pair_total {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (a b : C) : sPair E a b + sPair E b a = 1 := by
  classical
  by_cases h : a = b
  · subst b; norm_num [sPair]
  rw [sPair, sPair, if_neg h, if_neg (Ne.symm h), ← eq_sub_iff_add_eq', frac_compl]
  congr 1
  funext v
  apply propext
  let _ := E.strictTotal v
  constructor
  · intro h₁ h₂
    exact (irrefl_of (E.prefers v) _ (trans_of (E.prefers v) h₁ h₂))
  · intro hn
    exact (trichotomous_of _ a b).resolve_left hn |>.resolve_left h

private theorem vf_cover {V : Type*} [Fintype V] {P Q R : V → Prop}
    (h : ∀ v, P v → Q v ∨ R v) : voterFrac V P ≤ voterFrac V Q + voterFrac V R := by
  classical
  unfold voterFrac
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h v (Finset.mem_filter.mp hv).2

private theorem cover_pair {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) {i a j : C} (hj : j ≠ i) (hja : j ≠ a) :
    sPair E i j ≤ sPair E a j + sPair E i a := by
  classical
  by_cases h : i = a
  · subst a
    rw [show sPair E i i = 1/2 by simp [sPair]]
    linarith
  rw [sPair, if_neg (Ne.symm hj), sPair, if_neg (Ne.symm hja), sPair, if_neg h]
  apply vf_cover
  intro v hv
  let _ := E.strictTotal v
  rcases trichotomous_of (E.prefers v) i a with ha|ha|ha
  · exact Or.inr ha
  · exact False.elim (h ha)
  · exact Or.inl (trans_of (E.prefers v) ha hv)

private noncomputable def votes {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (D : C → ℝ) (S : Finset C) (i : C) : ℝ :=
  ∑ j ∈ S, D j * sPair E i j

private theorem diagonal {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (A : Finset C) :
    (∑ a ∈ A, D a * votes E D A a) = mass D A * mass D A / 2 := by
  classical
  let f (i j : C) := D i * (D j * sPair E i j)
  let x := ∑ a ∈ A, ∑ j ∈ A, f a j
  have cross : x + x = mass D A * mass D A := by
    have hs : x = ∑ a ∈ A, ∑ j ∈ A, f j a := Finset.sum_comm
    calc
      _ = x + ∑ a ∈ A, ∑ j ∈ A, f j a := congrArg (x + ·) hs
      _ = _ := by
        unfold x mass
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold f
        linear_combination D a * D j * pair_total E a j
  have hx : (∑ a ∈ A, D a * votes E D A a) = x := by simp only [votes, x, f, Finset.mul_sum]
  linarith

private theorem local_bound {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsLottery D)
    (δ : ℝ) (hbest : ∀ i, sCandLot E i D ≤ 1 / 2 + δ)
    (A : Finset C) (i : C) (hi : i ∈ A)
    (r : ℝ) (hgood : ∀ j ∈ Aᶜ, 1 - r ≤ sPair E i j)
    (ε : ℝ) (he : 0 ≤ ε) (hd : δ = ε ^ 2) (hq : ε < mass D Aᶜ) :
    ∑ j ∈ Aᶜ, sSetCand E A j * D j ≤ min (1 / 2) r + 2 * ε := by
  classical
  let T := Aᶜ
  let p := mass D A
  let q := mass D T
  let x := ∑ a ∈ A, D a * votes E D T a
  let v := votes E D T i
  let L := ∑ j ∈ T, sSetCand E A j * D j
  have hpq : p + q = 1 := (Finset.sum_add_sum_compl A D).trans hD.2
  have hp : 0 ≤ p := Finset.sum_nonneg (fun a _ => hD.1 a)
  have hq0 : 0 < q := he.trans_lt hq
  have hq' : ε < q := hq
  have hδ : δ ≤ ε := by nlinarith
  have hsplit (a : C) : votes E D A a + votes E D T a ≤ 1/2 + δ := by
    unfold votes
    rw [Finset.sum_add_sum_compl]
    exact hbest _
  have hub : x ≤ p * (q/2 + δ) := by
    have h := Finset.sum_le_sum (s := A) (fun a _ => mul_le_mul_of_nonneg_left (hsplit a) (hD.1 a))
    simp only [mul_add, Finset.sum_add_distrib, diagonal, ← Finset.sum_mul] at h
    change p * p / 2 + x ≤ p * (1/2) + p * δ at h
    nlinarith [congrArg (p * ·) hpq]
  have hlow : q * (1 - r) ≤ v := by
    unfold q mass v votes
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hgood _ hj) (hD.1 j)
  have hcov (a : C) (ha : a ∈ A) : v ≤ votes E D T a + q * sPair E i a := by
    unfold v votes q mass
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← mul_add]
    have hn := Finset.mem_compl.mp hj
    exact mul_le_mul_of_nonneg_left (cover_pair E
      (fun heq => hn (heq ▸ hi)) (fun heq => hn (heq ▸ ha))) (hD.1 j)
  have hcross : p * v ≤ x + q * votes E D A i := by
    unfold p mass x
    rw [Finset.sum_mul, votes, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a ha
    rw [mul_left_comm q, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hcov a ha) (hD.1 a)
  have hv : v ≤ x + q * (1/2 + δ) := by
    have h := mul_le_mul_of_nonneg_left (hsplit i) hq0.le
    change q * (votes E D A i + v) ≤ _ at h
    nlinarith [congrArg (· * v) hpq]
  have hqr : q/2 ≤ r + ε := by
    have heq : q * (q/2 - r) ≤ δ := by
      nlinarith only [hv, hlow, hub, congrArg (· * (q/2 + δ)) hpq]
    apply le_of_mul_le_mul_left _ hq0
    nlinarith
  have hpoint (a : C) (ha : a ∈ A) : L ≤ votes E D T a := by
    apply Finset.sum_le_sum
    intro j hj
    have hne : a ≠ j := fun h => Finset.mem_compl.mp hj (h ▸ ha)
    rw [mul_comm, sPair, if_neg hne]
    exact mul_le_mul_of_nonneg_left (vf_mono fun _ h => h _ ha) (hD.1 j)
  have hL : L ≤ q/2 + δ := by
    rcases hp.eq_or_lt with hp0|hp0
    · have hn : 0 ≤ votes E D A i := by
        apply Finset.sum_nonneg
        intro a _
        apply mul_nonneg (hD.1 _)
        unfold sPair voterFrac
        split <;> positivity
      linarith [hpoint i hi, hsplit i]
    · apply le_of_mul_le_mul_left _ hp0
      refine le_trans ?_ hub
      unfold p mass
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpoint a ha) (hD.1 a)
  rw [← min_add_add_right]
  exact le_min (by change L ≤ _; linarith) (by change L ≤ _; linarith)

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / Real.sqrt 10) (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < tau B D ε) :
    ell E B D t ≤ min (1 / 2) (rFun E B t) + 2 * ε := by
  classical
  let A := lowerSet B t
  have hi : B.istar ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.zero_at.le.trans ht0⟩
  have hq : ε < mass D Aᶜ := by
    by_contra! h
    have hc : Aᶜ = Finset.univ.filter fun j => t < B.x j := by
      ext j; simp [A, lowerSet]
    rw [hc] at h
    exact ht.not_ge (csInf_le ⟨0, fun _ hx => hx.1⟩ (show t ∈ {u : ℝ | 0 ≤ u ∧ tailMass B D u ≤ ε} from ⟨ht0, h⟩))
  have hg (j : C) (hj : j ∈ Aᶜ) : 1 - rFun E B t ≤ sPair E B.istar j := by
    have hn := Finset.mem_compl.mp hj
    have hjt : t < B.x j := by simpa [A, lowerSet] using hn
    have hne : B.istar ≠ j := fun h => hn (h ▸ hi)
    rw [rFun, sub_sub_cancel, sPair, if_neg hne]
    apply vf_mono
    intro v hv
    let _ := E.strictTotal v
    rcases trichotomous_of (E.prefers v) B.istar j with h|h|h
    · exact h
    · exact False.elim (hne h)
    · have hbad := hv j B.istar h
      rw [B.zero_at, sub_zero] at hbad
      exact False.elim (hjt.not_ge hbad)
  have hc : (Finset.univ.filter fun j => j ∉ A) = Aᶜ := by ext; simp
  unfold ell
  rw [show lowerSet B t = A from rfl, hc]
  exact local_bound E D hD.1 _ hD.2.2 A B.istar hi _ hg ε hε0 rfl hq
