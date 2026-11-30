-- Prove2me | Definitions.hex_ae.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:15.55604+00:00
-- url     : https://prove2.me/theorems/ae9273ff-9799-5daf-b82a-f6a3679feb84
-- title:
--   Chart Sum
-- statement:
--   Definitions and structural lemmas for Chart Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartSum.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section
variable {O E σ τ : Type} [CommRing O] [CommRing E] [Algebra O E]
end


