-- Prove2me | solution 1 for LipStableCA.observation_5_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:54.633856+00:00
-- url     : https://prove2.me/submissions/423793ea-f643-4d5e-95d7-554c57992de4

import Definitions.hex_46.hex_cf.Def_LipStableCA_targetProfile
import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
open ComplementFreeCA.CFRounding
open Classical

open LipStableCA

private theorem activeSum {n q : ℕ} {R : Type} [AddCommMonoid R] (hqn : q ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, q ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ i : Fin q, f (Fin.castLE hqn i) := by
  let e := Fin.castLE hqn
  have hi : Function.Injective e := fun i j h => Fin.ext (congrArg (@Fin.val n) h)
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hf
  by_contra! hl
  exact h (Finset.mem_image.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,rfl⟩)

private theorem target_props {m q k : ℕ} {Y : Fin q → Finset (Fin m)} (hY : Y ∈ targetTuples q k m) :
    (∀ a, (Y a).card = k) ∧ ∀ a b, a ≠ b → Disjoint (Y a) (Y b) := (Finset.mem_filter.mp hY).2

private theorem active_card {n m q : ℕ} (hqn : q ≤ n) (S : Alloc n m) :
    (∑ a : Fin q, (S.1 (Fin.castLE hqn a)).card) =
      (Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card := by
  symm
  apply Finset.card_biUnion
  intro a _ b _ hab
  exact S.2 _ _ (fun he => hab (Fin.ext (congrArg (@Fin.val n) he)))

private noncomputable def hits {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :=
  (Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card

private theorem target_sum {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :
    welfare (targetProfile Y : Profile n m) S.1 = (hits hqn Y S : ℝ) +
      ((Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card : ℝ) / m := by
  rw [welfare, activeSum hqn]
  · simp only [targetProfile, Fin.coe_castLE, Fin.isLt, dif_pos, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Nat.cast_sum, active_card, hits, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · intro i hi; simp [targetProfile, not_lt_of_ge hi]

theorem solution {n m q k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m)
    (Y : Fin q → Finset (Fin m)) (hY : Y ∈ targetTuples q k m) :
    IsProfile (targetProfile Y : Profile n m) ∧
    (∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i)) ∧
    opt (targetProfile Y : Profile n m) = (q : ℝ) + 1 ∧
    ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤
      ((Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card : ℝ) + 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by nlinarith)
  obtain ⟨hcard,hdis⟩ := target_props hY
  have strict : ∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i) := by
    intro i hi A B hAB
    simp only [targetProfile,dif_pos hi]
    apply add_lt_add_of_le_of_lt
    · split
      · next h => rw [if_pos (h.trans hAB.1)]
      · split <;> norm_num
    · exact div_lt_div_of_pos_right (by exact_mod_cast Finset.card_lt_card hAB) hm
  have val : IsProfile (targetProfile Y : Profile n m) := by
    intro i
    by_cases hi : i.val < q
    · constructor
      · have hn : ¬ Y ⟨i.val,hi⟩ ⊆ ∅ := by
          intro h
          have := Finset.card_le_card h
          rw [hcard, Finset.card_empty] at this
          omega
        simp [IsNormalized, targetProfile, hi, hn]
      · intro A B h
        by_cases hh : A = B
        · rw [hh]
        exact (strict i hi _ _ ⟨h,fun h' => hh (Finset.Subset.antisymm h h')⟩).le
    · simp [IsValuation, IsNormalized, IsMonotone, targetProfile, hi]
  have upper : ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤ (hits hqn Y S : ℝ) + 1 := by
    intro S
    rw [target_sum hqn]
    apply add_le_add_right
    apply (div_le_one hm).mpr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  refine ⟨val, strict, le_antisymm ?_ ?_, upper⟩
  · apply Finset.sup'_le
    intro S _
    apply (upper S).trans
    apply add_le_add_left
    unfold hits
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  · let a₀ : Fin q := ⟨0,hq⟩
    let U := Finset.univ.biUnion Y
    let A := fun a => Y a ∪ (if a = a₀ then Finset.univ \ U else ∅)
    have hsub : ∀ a, Y a ⊆ A a := fun _ => Finset.subset_union_left
    have hzero : ∀ a, Disjoint (Y a) (Finset.univ \ U) := by
      intro a
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hj⟩)
    have hA : ∀ a b, a ≠ b → Disjoint (A a) (A b) := by
      intro a b hab
      by_cases ha : a = a₀ <;> by_cases hb : b = a₀
      · exact (hab (ha.trans hb.symm)).elim
      · unfold A; rw [if_pos ha, if_neg hb, Finset.union_empty, Finset.disjoint_union_left]
        exact ⟨hdis a b hab,(hzero b).symm⟩
      · unfold A; rw [if_neg ha, if_pos hb, Finset.union_empty, Finset.disjoint_union_right]
        exact ⟨hdis a b hab,hzero a⟩
      · unfold A; rw [if_neg ha, if_neg hb, Finset.union_empty, Finset.union_empty]
        exact hdis a b hab
    let S : Alloc n m := ⟨fun i => if hi : i.val < q then A ⟨i.val,hi⟩ else ∅,by
      intro i j h
      dsimp only
      split_ifs
      · exact hA _ _ (fun he => h (Fin.ext (congrArg (@Fin.val q) he)))
      all_goals simp⟩
    have he : ∀ a, S.1 (Fin.castLE hqn a) = A a := by
      intro a
      change (if hi : a.val < q then A ⟨a.val,hi⟩ else ∅) = A a
      rw [dif_pos a.isLt]
    have hall : Finset.univ.biUnion A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      by_cases hj : j ∈ U
      · obtain ⟨a,ha,hja⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨a,ha,hsub a hja⟩
      · exact Finset.mem_biUnion.mpr ⟨a₀,Finset.mem_univ _,by simp [A,hj]⟩
    have hsum := target_sum hqn Y S
    simp only [hits,he,hsub,Finset.filter_true,hall,Finset.card_univ,Fintype.card_fin,div_self hm.ne'] at hsum
    rw [← hsum]
    exact Finset.le_sup' (f := fun T : Alloc n m => welfare (targetProfile Y) T.1) (Finset.mem_univ S)
