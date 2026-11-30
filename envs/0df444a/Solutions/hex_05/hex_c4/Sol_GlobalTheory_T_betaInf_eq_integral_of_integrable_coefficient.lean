-- Prove2me | solution 1 for GlobalTheory.T.betaInf_eq_integral_of_integrable_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:09.322776+00:00
-- url     : https://prove2.me/submissions/80c7654c-d9ce-481d-ad97-bc1c6d694bce

import Mathlib
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficient
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficientStatement
import Theorems.hex_29.hex_12.Thm_GlobalTheory_RegularisedIntegral_betaInf_eq_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (A : ℝ) (F : Mx k r → (Wq →L[ℂ] Wp)), B.AB k r ≤ A → B.InCC A 4 F → Integrable (B.Ph D F F) D.μSS → B.betaInf D F F = ∫ p, B.xiTau D (1, 1) p * B.Ph D F F p ∂D.μSS := by
  first | exact @GlobalTheory.RegularisedIntegral.betaInf_eq_integral | exact GlobalTheory.RegularisedIntegral.betaInf_eq_integral | (intros; apply GlobalTheory.RegularisedIntegral.betaInf_eq_integral <;> assumption)
end _root_.GlobalTheory.T
