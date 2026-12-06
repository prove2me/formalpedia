-- Prove2me | solution 1 for GlobalTheory.ThLoc.KapNonSplit.norm_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:30.561791+00:00
-- url     : https://prove2.me/submissions/48dc1c40-306c-421f-bd7c-393914baa60d

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_d2.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_DetMemOfEntries
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_9e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOneOfTrace
import Definitions.hex_70.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaOnNonsplitPrimes
import Theorems.hex_e1.hex_22.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_rt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.KapNonSplit
theorem solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (l : ℕ) [Fact l.Prime]
    (hl : ∀ p : ℕ, p.Prime → SplitK D p → p ≠ l) (ι : ℂ ≃+* ℂ_[l]) : ‖ι B.kappa‖ = 1 := by
  show ‖ι (∏ᶠ p : {p : ℕ // p.Prime ∧ SplitK D p}, B.kc.rt p ^ (-(B.kc.yP p)))‖ = 1
  refine finprod_induction (fun z => ‖ι z‖ = 1) (by simp) (fun x y hx hy => ?_) (fun p => ?_)
  · simp only [map_mul, norm_mul, hx, hy, one_mul]
  · simp only [map_zpow₀, norm_zpow]
    rw [norm_rt B.kc l ι p.1 p.2.1 p.2.2 (hl p.1 p.2.1 p.2.2), one_zpow]
