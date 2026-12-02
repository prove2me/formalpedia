-- Prove2me | solution 1 for GlobalTheory.FrameSumBound.frame_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:29:26.728078+00:00
-- url     : https://prove2.me/submissions/ede1b9d4-6a69-46ba-ad53-b9b0b58831f2

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_FrameSumBound_isOrth_lact
import Theorems.hex_b7.hex_b1.Thm_GlobalTheory_FrameSumBound_isUpq_frame
import Theorems.hex_e0.hex_af.Thm_GlobalTheory_FrameSumBound_quot_eq
import Theorems.hex_c2.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_norm_dmin_orth
import Theorems.hex_87.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_sum
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FrameSumBound
theorem _root_.solution :
    (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → PropDisc X → ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ X.Γ, γ ≠ 1 → ∃ (τ : X.Ψ) (a b : Fin r), c ≤ ‖((mat x0 τ)⁻¹ * (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x0 τ - 1) a b‖) → (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → PropDisc X → ∀ s : ℝ, 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < s → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x, IsOrth X x → ∑' γ : X.Γ, ENNReal.ofReal ((∏ τ : X.Ψ, ‖dmin X.Gm (lact γ.1 x) τ (⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ : Fin (r + 1))‖ / ‖lminor ((mat x0 τ)⁻¹ * mat (lact γ.1 x) τ) (⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ : Fin (r + 1))‖ ^ 2) ^ s) ≤ C) := by
  intro hsep r X x0 h0 hPD s hs
  obtain ⟨c, hc, hcs⟩ := hsep r X x0 h0 hPD
  have hr : r - X.p0 + X.p0 = r := Nat.sub_add_cancel X.p0_le
  obtain ⟨C, hC, hb⟩ := sumBd_sum (p := r - X.p0) (q := X.p0) (f := X.Ψ.card) (s := s)
    (by rw [hr]; exact hs) hc
  refine ⟨C, hC, fun x hx => ?_⟩
  let eΨ : Fin X.Ψ.card ≃ X.Ψ := X.Ψ.equivFin.symm
  have key := hb X.Γ (fun γ k => ((mat x0 (eΨ k))⁻¹ * mat (lact γ.1 x) (eΨ k)).submatrix
      (swapIdx X.p0_le) (swapIdx X.p0_le))
    (fun γ k => isUpq_frame X h0 (isOrth_lact X γ.2 hx) _)
    (fun γ δ hne => by
      have hmem : δ.1 * γ.1⁻¹ ∈ X.Γ := X.Γ.mul_mem δ.2 (X.Γ.inv_mem γ.2)
      have hne1 : δ.1 * γ.1⁻¹ ≠ 1 := fun h => hne (Subtype.ext (mul_inv_eq_one.mp h).symm)
      obtain ⟨τ, a, b, hab⟩ := hcs _ hmem hne1
      refine ⟨eΨ.symm τ, (swapIdx X.p0_le).symm a, (swapIdx X.p0_le).symm b, ?_⟩
      rw [Equiv.apply_symm_apply, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
        quot_eq X h0 hx, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [Matrix.sub_apply] at hab
      convert hab using 3
      simp [Matrix.one_apply])
  refine le_trans (le_of_eq ?_) key
  refine tsum_congr fun γ => ?_
  congr 1
  rw [← Real.finset_prod_rpow _ _ (fun τ _ => by positivity), ← eΨ.prod_comp]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [IC.norm_dmin_orth X (isOrth_lact X γ.2 hx), one_div, Complex.normSq_eq_norm_sq]
  have hm : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      lminor M (⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ : Fin (r + 1)) =
        (M.submatrix (swapIdx X.p0_le) (swapIdx X.p0_le)).toBlocks₂₂.det := fun M => by
    unfold lminor
    congr 1
  rw [hm]
end GlobalTheory.FrameSumBound
