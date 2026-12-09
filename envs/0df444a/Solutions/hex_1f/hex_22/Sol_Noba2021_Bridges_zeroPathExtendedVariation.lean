-- Prove2me | solution 1 for Noba2021.Bridges.zeroPathExtendedVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:34:41.083124+00:00
-- url     : https://prove2.me/submissions/fdf098af-3bc7-47d8-a6f6-2ee2acca57e1

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (x : ℝ) (h0 : X 0 = 0)
    (hBV : LocallyBoundedVariationOn X univ) (t : ℝ≥0) :
    let Y (s : ℝ) := if s < 0 then 0 else x + X s.toNNReal
    eVariationOn Y (Icc (-1 : ℝ) (t : ℝ)) =
      ENNReal.ofReal (variationOnFromTo X univ 0 t + |x|) := by
  dsimp only
  let Y (s : ℝ) := if s < 0 then 0 else x + X s.toNNReal
  have hleft : eVariationOn Y (Icc (-1 : ℝ) 0) = ENNReal.ofReal |x| := by
    have h₀ (s : ℝ) (hs : s < 0) : Y s = 0 := if_pos hs
    have h₁ : Y 0 = x := by simp [Y,h0]
    by_cases hx : 0 ≤ x
    · have hY : MonotoneOn Y (Icc (-1 : ℝ) 0) := by
        intro u hu v hv huv
        rcases lt_or_eq_of_le hv.2 with hv' | rfl
        · rw [h₀ v hv',h₀ u (huv.trans_lt hv')]
        · rcases lt_or_eq_of_le hu.2 with hu' | rfl
          · rwa [h₀ u hu',h₁]
          · exact le_rfl
      have hh := hY.eVariationOn_eq (a := (-1 : ℝ)) (b := 0)
        (show (-1:ℝ) ∈ Icc (-1:ℝ) 0 from ⟨le_rfl,by norm_num⟩)
        (show (0:ℝ) ∈ Icc (-1:ℝ) 0 from ⟨by norm_num,le_rfl⟩)
      simpa [h₀ (-1) (by norm_num),h₁,abs_of_nonneg hx] using hh
    · have hneg : eVariationOn Y (Icc (-1 : ℝ) 0) =
          eVariationOn (fun s => -Y s) (Icc (-1 : ℝ) 0) := by
        unfold eVariationOn
        congr 1 with q : 1
        apply Finset.sum_congr rfl
        intro j hj
        simp only [edist_dist,Real.dist_eq,neg_sub_neg,abs_sub_comm]
      rw [hneg]
      have hY : MonotoneOn (fun s => -Y s) (Icc (-1 : ℝ) 0) := by
        intro s hs u hu hsu
        change -Y s ≤ -Y u
        rcases lt_or_eq_of_le hu.2 with hu' | rfl
        · rw [h₀ u hu',h₀ s (hsu.trans_lt hu')]
        · rcases lt_or_eq_of_le hs.2 with hs' | rfl
          · rw [h₀ s hs',h₁]; linarith
          · exact le_rfl
      have hh := hY.eVariationOn_eq (a := (-1 : ℝ)) (b := 0)
        (show (-1:ℝ) ∈ Icc (-1:ℝ) 0 from ⟨le_rfl,by norm_num⟩)
        (show (0:ℝ) ∈ Icc (-1:ℝ) 0 from ⟨by norm_num,le_rfl⟩)
      simpa [h₀ (-1) (by norm_num),h₁,abs_of_neg (lt_of_not_ge hx)] using hh
  have hright : eVariationOn Y (Icc 0 (t : ℝ)) = eVariationOn X (Icc 0 t) := by
    have hYeq : EqOn Y (fun s => x + X s.toNNReal) (Icc 0 (t : ℝ)) :=
      fun s hs => if_neg hs.1.not_gt
    rw [eVariationOn.eq_of_eqOn hYeq]
    have hset : Real.toNNReal '' Icc 0 (t : ℝ) = Icc 0 t := by
      ext s
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨bot_le,by simpa using Real.toNNReal_mono hu.2⟩
      · intro hs
        exact ⟨(s : ℝ),⟨s.coe_nonneg,by exact_mod_cast hs.2⟩,Real.toNNReal_coe⟩
    change eVariationOn ((fun u : ℝ≥0 => x + X u) ∘ Real.toNNReal) (Icc 0 (t : ℝ)) = _
    rw [eVariationOn.comp_eq_of_monotoneOn (fun u : ℝ≥0 => x + X u) Real.toNNReal
      (fun _ _ _ _ h => Real.toNNReal_mono h),hset]
    unfold eVariationOn
    congr 1 with q : 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [edist_dist,Real.dist_eq]
  have hsplit : eVariationOn Y (Icc (-1:ℝ) 0) + eVariationOn Y (Icc 0 (t:ℝ)) =
      eVariationOn Y (Icc (-1:ℝ) (t:ℝ)) := by
    simpa using eVariationOn.Icc_add_Icc (s := (univ : Set ℝ)) Y
      (show (-1:ℝ) ≤ 0 by norm_num) t.coe_nonneg (mem_univ (0 : ℝ))
  have hfin : eVariationOn X (Icc 0 t) ≠ ⊤ := by simpa [BoundedVariationOn] using hBV 0 t (mem_univ _) (mem_univ _)
  have he : ENNReal.ofReal (variationOnFromTo X univ 0 t) = eVariationOn X (Icc 0 t) := by
    rw [variationOnFromTo.eq_of_le _ _ (show (0 : ℝ≥0) ≤ t from bot_le),univ_inter]
    exact ENNReal.ofReal_toReal hfin
  rw [← hsplit,hleft,hright,← he,add_comm]
  exact (ENNReal.ofReal_add (variationOnFromTo.nonneg_of_le X univ (show (0:ℝ≥0) ≤ t from bot_le)) (abs_nonneg x)).symm
