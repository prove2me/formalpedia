-- Prove2me | solution 1 for GlobalTheory.FrameThetaCompare.lower_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:08:39.913716+00:00
-- url     : https://prove2.me/submissions/129c3911-dd51-424f-9c31-1a43c4786871

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_8d.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantFamilyNorms
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_CurvatureFamilyNorm
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BorelDiagNeZero
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.CurvatureFamilyNorm
open GlobalTheory GlobalTheory.FrameThetaCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FrameThetaCompare
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) {N : ℕ} (w : Fin N → Frame X.Ψ r → ℂ) (c : ℝ)
    (ph : Frame X.Ψ r → ℝ) :
    (∃ C : ℝ, ∀ x ∈ X.dom, Real.exp (-(C + c * ph x)) ≤ famNorm X la w x) ↔
      ∃ K : ℝ, ∀ x ∈ X.dom, Real.exp (-(2 * c * ph x)) ≤ K * ∑ k, X.pnorm la (w k) x ^ 2 := by
  have hs : ∀ x, 0 ≤ ∑ k, X.pnorm la (w k) x ^ 2 := fun x => by positivity
  have he : ∀ C x, Real.exp (-(2 * c * ph x)) = Real.exp (2 * C) * Real.exp (-(C + c * ph x)) ^ 2 :=
    fun C x => by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  constructor
  · rintro ⟨C, h⟩
    refine ⟨Real.exp (2 * C), fun x hx => ?_⟩
    rw [he C]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (Real.exp_pos _).le (hs x)).1 (h x hx))
      (Real.exp_pos _).le
  · rintro ⟨K, h⟩
    refine ⟨K / 2, fun x hx => (Real.le_sqrt (Real.exp_pos _).le (hs x)).2 ?_⟩
    have h1 := h x hx
    rw [he (K / 2)] at h1
    have h2 : K ≤ Real.exp (2 * (K / 2)) := by have := Real.add_one_le_exp (2 * (K / 2)); linarith
    exact le_of_mul_le_mul_left (h1.trans (mul_le_mul_of_nonneg_right h2 (hs x))) (Real.exp_pos _)
end GlobalTheory.FrameThetaCompare
