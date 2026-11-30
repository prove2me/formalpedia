-- Prove2me | Definitions.hex_8e.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermCard
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermCard
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:49:43.958904+00:00
-- url     : https://prove2.me/theorems/8e7e9a12-e663-5d51-a1dd-51609ad8451a
-- title:
--   Iw Perm Card
-- statement:
--   Definitions and structural lemmas for Iw Perm Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwPermCard.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_f7.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleOrbit
import Definitions.hex_e2.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwLenStep
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools.PermCard
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end UpperTheory.V.AlgebraTools.PermCard


