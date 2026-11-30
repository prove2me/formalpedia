-- Prove2me | Definitions.hex_86.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartCut
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:17:20.269509+00:00
-- url     : https://prove2.me/theorems/86316850-775a-56ca-902b-524f79305a4b
-- title:
--   Chart Cut
-- statement:
--   Definitions and structural lemmas for Chart Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartCut.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section SlopeTestRemainingChoices
open MvPowerSeries Formalism.FG.SolveVAux
variable {E σ τ Y : Type} [CommRing E] [AddCommGroup Y]
end SlopeTestRemainingChoices


