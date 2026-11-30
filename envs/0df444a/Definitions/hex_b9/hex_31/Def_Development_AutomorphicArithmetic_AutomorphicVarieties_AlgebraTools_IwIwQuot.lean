-- Prove2me | Definitions.hex_b9.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwIwQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwIwQuot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:15:35.277561+00:00
-- url     : https://prove2.me/theorems/b9319c9e-7245-4bd7-ba12-6a150aa414e3
-- title:
--   Iw Iw Quot
-- statement:
--   Definitions and structural lemmas for Iw Iw Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwIwQuot.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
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
namespace UpperTheory.V.AlgebraTools
section Ring
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] [LinearOrder n]
end Ring
section Loc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
end Loc
end UpperTheory.V.AlgebraTools


