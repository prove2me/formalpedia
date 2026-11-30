-- Prove2me | Definitions.hex_aa.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_WeightedPresExistsAlgHomExtensionOfAdicComplete
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_WeightedPresExistsAlgHomExtensionOfAdicComplete
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:40.881132+00:00
-- url     : https://prove2.me/theorems/aa2a8c4a-483d-5787-b08f-4fd8f43819eb
-- title:
--   Weighted Pres Exists Alg Hom Extension Of Adic Complete
-- statement:
--   Definitions and structural lemmas for Weighted Pres Exists Alg Hom Extension Of Adic Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/WeightedPresExistsAlgHomExtensionOfAdicComplete.lean

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
section SlopeTestRemainingChoices
open MvPowerSeries
variable {O X R K : Type} [CommRing O] [AddCommGroup X] [CommRing R] [Algebra O R] (W : WPres O X R)
  [CommRing K] [Algebra O K] (ξ : W.A →ₐ[O] K)
variable [Module.Free ℤ X] [Module.Finite ℤ X] {B : Type} [CommRing B] [Algebra O B] (ι : B →ₐ[O] K)
  (t : Multiplicative X →* Kˣ) (g : MvPowerSeries W.σ O →ₐ[O] B)
end SlopeTestRemainingChoices


