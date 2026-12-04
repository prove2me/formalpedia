-- Prove2me | Definitions.hex_f3.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_GradedChart
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_GradedChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:11.483748+00:00
-- url     : https://prove2.me/theorems/f3551c9e-e435-50c3-93e9-291a6328a1d4
-- title:
--   Graded Chart
-- statement:
--   Definitions and structural lemmas for Graded Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/GradedChart.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_0a.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ChartChange
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
section SlopeTestRemainingChoices
open MvPowerSeries
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {Y : Type} [AddCommGroup Y]
variable {E : Type} [Field E] [Algebra O E] {τ : Type}
end SlopeTestRemainingChoices


