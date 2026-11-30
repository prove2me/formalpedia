-- Prove2me | Definitions.hex_79.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficients
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:16:37.822249+00:00
-- url     : https://prove2.me/theorems/790dd793-686f-57a2-8410-f120dcfb1269
-- title:
--   Low Coefficients Of Parameter Coefficients
-- statement:
--   Definitions and structural lemmas for Low Coefficients Of Parameter Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LowCoefficientsOfParameterCoefficients.lean

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
namespace GlobalTheory.TwU
def LowZero {ι K : Type} [Field K] (a : ℕ) (f : MvPowerSeries ι K) : Prop :=
  ∀ m : ι →₀ ℕ, m.degree < a → MvPowerSeries.coeff m f = 0
end GlobalTheory.TwU


