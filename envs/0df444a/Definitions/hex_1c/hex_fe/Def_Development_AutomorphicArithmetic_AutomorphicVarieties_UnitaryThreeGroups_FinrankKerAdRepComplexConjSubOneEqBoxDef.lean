-- Prove2me | Definitions.hex_1c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_FinrankKerAdRepComplexConjSubOneEqBoxDef
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_FinrankKerAdRepComplexConjSubOneEqBoxDef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:29.009827+00:00
-- url     : https://prove2.me/theorems/1cfe95fd-a25d-5082-b4c0-d8f88a878c17
-- title:
--   Finrank Ker Ad Rep Complex Conj Sub One Eq Box Def
-- statement:
--   Definitions and structural lemmas for Finrank Ker Ad Rep Complex Conj Sub One Eq Box Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/FinrankKerAdRepComplexConjSubOneEqBoxDef.lean

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg
namespace UpperTheory.V.U3.FixDim
variable {k : Type} [Field k]
def sw (k : Type) [Field k] : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) k := Matrix.fromBlocks 0 1 1 0
def am (x y z : k) : Matrix (Fin 3) (Fin 3) k := !![x, y, 0; z, 0, -y; 0, -z, -x]
def bm (x y z : k) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) k :=
  Matrix.fromBlocks (am x y z) 0 0 (am x y z)
end UpperTheory.V.U3.FixDim


