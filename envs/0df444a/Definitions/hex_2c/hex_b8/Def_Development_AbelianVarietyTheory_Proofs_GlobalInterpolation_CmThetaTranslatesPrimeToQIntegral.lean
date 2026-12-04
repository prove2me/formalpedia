-- Prove2me | Definitions.hex_2c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmThetaTranslatesPrimeToQIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmThetaTranslatesPrimeToQIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:59:13.321705+00:00
-- url     : https://prove2.me/theorems/2cb83b64-f8d8-5001-a48d-e00f4bcbdbb0
-- title:
--   Cm Theta Translates Prime To QIntegral
-- statement:
--   Definitions and structural lemmas for Cm Theta Translates Prime To QIntegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmThetaTranslatesPrimeToQIntegral.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnitStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrimeStatement
import Definitions.hex_3a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslatePrimeToOrderPreservesThetaIntegralityStatement
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraicStatement
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open Formalism.L2.Th1.F (herm altE cmTheta)
open scoped ComplexConjugate ComplexOrder
namespace GlobalTheory.MomN
def latOne (L : PeriodPair) : Submodule ℤ (Fin 1 → ℂ) :=
  L.lattice.comap (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℤ] ℂ)
def setupOne (d : ℕ) (L : PeriodPair) : JMB.Setup 1 := ⟨d, hOne L (Fin 1), latOne L⟩
section Lat
variable (d : ℕ) (L : PeriodPair) (hst : ∀ x ∈ L.lattice, cmTheta 1 d * x ∈ L.lattice)
include hst
end Lat
section Main
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
def eOne (_B : Base D cc δ) : (Fin 1 → ℂ) → ℂ := fun z => _B.th0 (z 0)
end Main
end GlobalTheory.MomN


