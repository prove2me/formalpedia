-- Prove2me | Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:33.107483+00:00
-- url     : https://prove2.me/theorems/74512e54-8cc5-50fa-aac5-b35fde5ec049
-- title:
--   Mop Base
-- statement:
--   Definitions and structural lemmas for Mop Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
namespace UpperTheory.V.U3.Mop
def nEq {G R : Type} [Group G] [CommRing R] (c g₁ : G) (r : G →* GG 3 R) : Fin 8 → R :=
  ![(r c).mat 0 0 - 1, (r c).mat 1 1 - 1, (r c).mat 0 1, (r c).mat 1 0, (r c).mat 0 2, (r c).mat 2 0,
    zmat c g₁ r 0 1, zmat c g₁ r 1 0]
def nWt : Fin 8 → ℤ := ![0, 0, 1, -1, 2, -2, 1, -1]
end UpperTheory.V.U3.Mop


