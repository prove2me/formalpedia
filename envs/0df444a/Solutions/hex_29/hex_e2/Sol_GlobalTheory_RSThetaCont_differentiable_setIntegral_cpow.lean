-- Prove2me | solution 1 for GlobalTheory.RSThetaCont.differentiable_setIntegral_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:19.355355+00:00
-- url     : https://prove2.me/submissions/fbe748d4-a169-4131-aebf-bd3658c5eb1a

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_05.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralPoleRapidKernelSpanStatement
import Definitions.hex_00.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralCharsStatement
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainDetShellLatticeGLStatement
import Definitions.hex_4d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralAbsDetCpowBoundedShellEntireStatement
import Definitions.hex_4e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralDetLeOneEqGeometricSeriesShellsStatement
import Definitions.hex_2a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAnalyticSubOneDivOneSubUnitMulExpStatement
import Definitions.hex_67.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralContinuationNearRealHalfLinePoleOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_bf.hex_2c.Thm_GlobalTheory_T_integral_absDet_cpow_bounded_shell_entire


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.RSThetaCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSThetaCont
theorem _root_.solution (μ : Measure (GA E a)) {S : Set (GA E a)} (hSm : NullMeasurableSet S μ) (hS : μ S < ⊤) {c : ℝ} (hc : 0 < c)
    (hδ : ∀ g ∈ S, c ≤ (ideleModule E (GeneralLinearGroup.det g) : ℝ) ∧ (ideleModule E (GeneralLinearGroup.det g) : ℝ) ≤ 1)
    {F : GA E a → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) :
    Differentiable ℂ fun s : ℂ => ∫ g in S, F g * ((ideleModule E (GeneralLinearGroup.det g) : ℝ) : ℂ) ^ (s - 1) ∂μ := by
  exact GlobalTheory.T.integral_absDet_cpow_bounded_shell_entire E a μ S hSm hS c hc hδ F hF C hC
end GlobalTheory.RSThetaCont
