-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.thinning_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:11.325306+00:00
-- url     : https://prove2.me/submissions/f0b301d3-3845-45fd-b613-42e12b8e74dd

import Theorems.hex_70.hex_75.Thm_ThinningSprinkling306_ToughCycles_Aux_sampleProbability_eq_sum
import Theorems.hex_98.hex_23.Thm_ThinningSprinkling306_ToughCycles_Aux_independentProbability_eq_sum
import Definitions.hex_d0.hex_6c.Def_ThinningSprinkling306_ToughCycles_Cuts

open ThinningSprinkling306.ToughCycles

namespace L41

lemma pp_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : (probabilityParameter q : ℝ) = q := by
  show max 0 (min 1 q) = q
  rw [min_eq_right h1, max_eq_right h0]

lemma mem_component {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ ∃ (hv : v ∈ W) (hu : u ∈ W),
      (G.induce (W : Set (Fin n))).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  classical
  unfold component
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hv, hu, h⟩; exact ⟨hu, hv, hu, h⟩

lemma self_mem {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ W) : v ∈ component G W v :=
  mem_component.2 ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

lemma comp_mono {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)} (h : Y ⊆ X) (v : Fin n) :
    component G Y v ⊆ component G X v := by
  intro u hu
  obtain ⟨hv, hu, r⟩ := mem_component.1 hu
  refine mem_component.2 ⟨h hv, h hu, ?_⟩
  have hle : (Y : Set (Fin n)) ≤ (X : Set (Fin n)) := by
    intro z hz; exact h hz
  exact r.map (SimpleGraph.induceHomOfLE G hle).toHom

lemma comp_eq {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {u v : Fin n}
    (h : u ∈ component G X v) : component G X u = component G X v := by
  obtain ⟨hv, hu, r⟩ := mem_component.1 h
  ext w
  constructor
  · intro hw
    obtain ⟨hu', hw', r'⟩ := mem_component.1 hw
    exact mem_component.2 ⟨hv, hw', r.trans r'⟩
  · intro hw
    obtain ⟨hv', hw', r'⟩ := mem_component.1 hw
    exact mem_component.2 ⟨hu, hw', r.symm.trans r'⟩

lemma seeded_ge {n : ℕ} {G : SimpleGraph (Fin n)} {X W' A' T : Finset (Fin n)}
    (hW' : W' ⊆ X) (hA' : A' ⊆ W') (hT : T ⊆ A')
    (hinj : ∀ u ∈ T, ∀ v ∈ T, component G X u = component G X v → u = v) :
    T.card ≤ (seededComponents G W' A').card := by
  classical
  apply Finset.card_le_card_of_injOn (component G W')
  · intro v hv
    have hvA : v ∈ A' := hT hv
    have hvW : v ∈ W' := hA' hvA
    unfold seededComponents components
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨v, hvW, rfl⟩, ⟨v, Finset.mem_inter.2 ⟨self_mem hvW, hvA⟩⟩⟩
  · intro u hu v hv huv
    apply hinj u hu v hv
    have hvW : v ∈ W' := hA' (hT hv)
    have h1 : v ∈ component G W' u := by
      have : v ∈ component G W' v := self_mem hvW
      simpa [huv] using this
    have h2 : v ∈ component G X u := comp_mono hW' u h1
    exact (comp_eq h2).symm

lemma reps {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β) :
    ∃ t ⊆ s, t.card = (s.image f).card ∧ ∀ u ∈ t, ∀ v ∈ t, f u = f v → u = v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x s hx ih =>
    obtain ⟨t, hts, htc, hti⟩ := ih
    by_cases hfx : f x ∈ s.image f
    · refine ⟨t, hts.trans (Finset.subset_insert _ _), ?_, hti⟩
      rw [Finset.image_insert, Finset.insert_eq_of_mem hfx, htc]
    · have hxt : x ∉ t := fun h => hx (hts h)
      refine ⟨insert x t, Finset.insert_subset_insert _ hts, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.card_insert_of_notMem hfx, Finset.card_insert_of_notMem hxt,
          htc]
      · intro u hu v hv huv
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · rfl
        · exact absurd (huv ▸ Finset.mem_image_of_mem f (hts hv)) hfx
        · exact absurd (huv ▸ Finset.mem_image_of_mem f (hts hu)) hfx
        · exact hti u hu v hv huv

lemma card_le_n {n : ℕ} (b : Finset (Fin n)) : b.card ≤ n := by
  simpa using Finset.card_le_univ b

lemma half_weight {n : ℕ} (b : Finset (Fin n)) :
    (1 / 2 : ℝ) ^ b.card * (1 - 1 / 2) ^ (n - b.card) = (1 / 2) ^ n := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' (card_le_n b)]

lemma count_sum {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ∑ b : Finset (Fin n), (if Disjoint b S ∧ T ⊆ b then (1 / 2 : ℝ) ^ n else 0)
      = (1 / 2) ^ (S.card + T.card) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : (Finset.univ.filter fun b : Finset (Fin n) => Disjoint b S ∧ T ⊆ b)
      = Finset.Icc T (Finset.univ \ S) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    rw [Finset.subset_sdiff]
    simp only [Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hTS : T ⊆ Finset.univ \ S := by
    rw [Finset.subset_sdiff]; exact ⟨Finset.subset_univ _, hST.symm⟩
  rw [hfil, Finset.card_Icc_finset hTS, Finset.card_univ_sdiff]
  simp only [Fintype.card_fin]
  have hle : S.card + T.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hST]; exact card_le_n _
  set m := n - S.card - T.card with hm
  have hn : n = m + (S.card + T.card) := by omega
  rw [show (1 / 2 : ℝ) ^ n = (1 / 2) ^ m * (1 / 2) ^ (S.card + T.card) by
    rw [← pow_add, ← hn]]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma geom (n : ℕ) : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma half_pow_rpow (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

end L41

open L41 in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (ε p t : ℝ)
    (hε : 0 < ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hG : Tough G t)
    (hscale : 2 ≤ ε * p ^ 2 * t)
    (hfail : (2 : ℝ) ^ (-(ε * p ^ 2 * t)) ≤
      sampleProbability p (fun W => ¬ ToughOn G W (ε * p ^ 2 * t))) :
    ∃ k : ℕ, 2 ≤ k ∧
      (2 : ℝ) ^ (-4 * (k : ℝ) * ε * p ^ 2 * t) ≤
        nestedProbability p (fun _ W A => k ≤ (seededComponents G W A).card) := by
  classical
  obtain ⟨hp0, hp1⟩ := hp
  set x := ε * p ^ 2 * t with hx
  set w : Finset (Fin n) → ℝ := fun W => p ^ W.card * (1 - p) ^ (n - W.card) with hw
  have hw0 : ∀ W, 0 ≤ w W := fun W => by
    simp only [hw]; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  set Good : ℕ → Finset (Fin n) → Prop := fun k a => ∃ S T : Finset (Fin n), S ⊆ a ∧
    (S.card : ℝ) < k * x ∧ T ⊆ a \ S ∧ T.card = k ∧
    ∀ u ∈ T, ∀ v ∈ T, component G (a \ S) u = component G (a \ S) v → u = v with hGood
  set Pk : ℕ → ℝ := fun k => ∑ a, if Good k a then w a else 0 with hPk
  set P1 : ℝ := ∑ a, if ¬ ToughOn G a x then w a else 0 with hP1def
  have hP1 : sampleProbability p (fun W => ¬ ToughOn G W x) = P1 := by
    rw [Aux.sampleProbability_eq_sum, Finset.sum_filter, pp_eq hp0 hp1, hP1def]
    apply Finset.sum_congr rfl; intro a _
    by_cases h : ToughOn G a x <;> simp [h, hw]
  rw [hP1] at hfail
  -- covering
  have hcover : ∀ a, ¬ ToughOn G a x → ∃ k ∈ Finset.range n, Good (k + 2) a := by
    intro a ha
    unfold ToughOn at ha
    push Not at ha
    obtain ⟨S, hSa, hc2, hlt⟩ := ha
    obtain ⟨T, hT, hTc, hTi⟩ := reps (a \ S) (component G (a \ S))
    have hcomp : components G (a \ S) = (a \ S).image (component G (a \ S)) := by
      unfold components; congr 1
    have hTc' : T.card = (components G (a \ S)).card := by rw [hTc, hcomp]
    have hcn : (components G (a \ S)).card ≤ n := by
      rw [← hTc']; exact card_le_n T
    refine ⟨(components G (a \ S)).card - 2, Finset.mem_range.2 (by omega), S, T, hSa, ?_, hT,
      by rw [hTc']; omega, hTi⟩
    have : ((((components G (a \ S)).card - 2 + 2 : ℕ)) : ℝ) = (components G (a \ S)).card := by
      congr 1; omega
    rw [this]; linarith
  have hle : P1 ≤ ∑ k ∈ Finset.range n, Pk (k + 2) := by
    simp only [hPk, hP1def]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : ¬ ToughOn G a x
    · rw [if_pos ha]
      obtain ⟨k, hk, hg⟩ := hcover a ha
      have := Finset.single_le_sum (f := fun k => if Good (k + 2) a then w a else 0)
        (fun i _ => by positivity) hk
      simpa [hg] using this
    · rw [if_neg ha]
      exact Finset.sum_nonneg (fun i _ => by positivity)
  have hP1pos : 0 < P1 := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hfail
  obtain ⟨k, hk, hkP⟩ : ∃ k ∈ Finset.range n, P1 * (1 / 2) ^ (k + 2) ≤ Pk (k + 2) := by
    by_contra h
    push Not at h
    have h1 : ∑ k ∈ Finset.range n, Pk (k + 2) ≤ ∑ k ∈ Finset.range n, P1 * (1 / 2) ^ (k + 2) :=
      Finset.sum_le_sum fun k hk => (h k hk).le
    rw [← Finset.mul_sum, geom] at h1
    have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    nlinarith
  set K := k + 2 with hK
  refine ⟨K, by omega, ?_⟩
  -- the nested probability as a triple sum
  set β : ℝ := (2 : ℝ) ^ (-((K : ℝ) * x + 2 * K)) with hβ
  have hnest : nestedProbability p (fun _ W A => K ≤ (seededComponents G W A).card) =
      ∑ a : Finset (Fin n), ∑ b : Finset (Fin n), ∑ c : Finset (Fin n),
        (if K ≤ (seededComponents G (a ∩ b) (a ∩ b ∩ c)).card then
          w a * ((1 / 2 : ℝ) ^ n * (1 / 2) ^ n) else 0) := by
    unfold nestedProbability
    rw [Aux.independentProbability_eq_sum, Finset.sum_filter]
    have hbij : Function.Bijective
        (fun y : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) => ![y.1, y.2.1, y.2.2]) := by
      constructor
      · intro y z h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp at h0 h1 h2
        exact Prod.ext h0 (Prod.ext h1 h2)
      · intro U
        exact ⟨(U 0, U 1, U 2), by funext i; fin_cases i <;> rfl⟩
    rw [← Fintype.sum_bijective _ hbij _ _ (fun y => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    split_ifs with h1
    · rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
        one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [pp_eq hp0 hp1, pp_eq (by norm_num) (by norm_num), half_weight b, half_weight c, hw]
      ring
    · rfl
  rw [hnest]
  have hinner : ∀ a, (if Good K a then w a * β else 0) ≤ ∑ b : Finset (Fin n),
      ∑ c : Finset (Fin n), (if K ≤ (seededComponents G (a ∩ b) (a ∩ b ∩ c)).card then
          w a * ((1 / 2 : ℝ) ^ n * (1 / 2) ^ n) else 0) := by
    intro a
    split_ifs with hg
    · obtain ⟨S, T, hSa, hSlt, hTa, hTK, hTi⟩ := hg
      have hST : Disjoint S T := by
        rw [Finset.subset_sdiff] at hTa; exact hTa.2.symm
      have step : ∀ b c : Finset (Fin n),
          (if Disjoint b S ∧ T ⊆ b then (1 / 2 : ℝ) ^ n else 0) *
            (if Disjoint c ∅ ∧ T ⊆ c then (1 / 2 : ℝ) ^ n else 0) * w a ≤
          (if K ≤ (seededComponents G (a ∩ b) (a ∩ b ∩ c)).card then
            w a * ((1 / 2 : ℝ) ^ n * (1 / 2) ^ n) else 0) := by
        intro b c
        by_cases h1 : Disjoint b S ∧ T ⊆ b
        · by_cases h2 : Disjoint c ∅ ∧ T ⊆ c
          · have hK' : K ≤ (seededComponents G (a ∩ b) (a ∩ b ∩ c)).card := by
              rw [← hTK]
              apply seeded_ge (X := a \ S)
              · intro z hz
                rw [Finset.mem_inter] at hz
                rw [Finset.mem_sdiff]
                exact ⟨hz.1, fun hzS => Finset.disjoint_left.1 h1.1 hz.2 hzS⟩
              · exact Finset.inter_subset_left
              · intro z hz
                have hza := (Finset.mem_sdiff.1 (hTa hz)).1
                exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hza, h1.2 hz⟩, h2.2 hz⟩
              · exact hTi
            rw [if_pos h1, if_pos h2, if_pos hK']; ring_nf; exact le_refl _
          · rw [if_neg h2]; simp only [mul_zero, zero_mul]
            split_ifs <;> positivity
        · rw [if_neg h1]; simp only [zero_mul]
          split_ifs <;> positivity
      calc w a * β ≤ (∑ b : Finset (Fin n), (if Disjoint b S ∧ T ⊆ b then (1 / 2 : ℝ) ^ n else 0)) *
            (∑ c : Finset (Fin n), (if Disjoint c ∅ ∧ T ⊆ c then (1 / 2 : ℝ) ^ n else 0)) * w a := by
            rw [count_sum S T hST, count_sum ∅ T (Finset.disjoint_empty_left _)]
            rw [mul_comm (w a)]
            apply mul_le_mul_of_nonneg_right _ (hw0 a)
            rw [Finset.card_empty, zero_add, ← pow_add, half_pow_rpow, hβ]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            rw [hTK]
            linarith
        _ = ∑ b : Finset (Fin n), ∑ c : Finset (Fin n),
            (if Disjoint b S ∧ T ⊆ b then (1 / 2 : ℝ) ^ n else 0) *
              (if Disjoint c ∅ ∧ T ⊆ c then (1 / 2 : ℝ) ^ n else 0) * w a := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => step b c
    · exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact mul_nonneg (hw0 a) (by positivity)
        · exact le_refl _
  have hsum : β * Pk K ≤ ∑ a : Finset (Fin n), ∑ b : Finset (Fin n),
      ∑ c : Finset (Fin n), (if K ≤ (seededComponents G (a ∩ b) (a ∩ b ∩ c)).card then
          w a * ((1 / 2 : ℝ) ^ n * (1 / 2) ^ n) else 0) := by
    simp only [hPk]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    refine le_trans ?_ (hinner a)
    split_ifs <;> simp [mul_comm]
  refine le_trans ?_ hsum
  -- arithmetic
  have hβpos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : β * ((2 : ℝ) ^ (-x) * (1 / 2) ^ K) ≤ β * Pk K := by
    apply mul_le_mul_of_nonneg_left _ hβpos.le
    calc (2 : ℝ) ^ (-x) * (1 / 2) ^ K ≤ P1 * (1 / 2) ^ K :=
          mul_le_mul_of_nonneg_right hfail (by positivity)
      _ ≤ Pk K := hkP
  refine le_trans ?_ h1
  rw [half_pow_rpow, hβ, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hxx : -4 * (K : ℝ) * ε * p ^ 2 * t = -4 * (K : ℝ) * x := by rw [hx]; ring
  rw [hxx]
  nlinarith
