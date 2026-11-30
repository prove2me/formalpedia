-- Prove2me | Definitions.hex_d4.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RegCosetFour
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RegCosetFour
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:15:26.508811+00:00
-- url     : https://prove2.me/theorems/d4caf305-3822-47d1-8eef-012dda768135
-- title:
--   Reg Coset Four
-- statement:
--   Definitions and structural lemmas for Reg Coset Four, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/RegCosetFour.lean

import Mathlib
import Definitions.hex_ed.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_IdCompMat
import Definitions.hex_79.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_AdjugateCornerEqMinor
import Definitions.hex_c2.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_DiscSwap
import Definitions.hex_d7.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RelWeight
import Definitions.hex_00.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_TorusTransfer
import Definitions.hex_b1.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Diagz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
namespace UpperTheory.V.AlgebraTools.RegFour
def Rel {K G : Type} [Field K] [Group G] (r : G →* Matrix (Fin 4) (Fin 4) K) (N : Subgroup G)
    (g : G) (i j : Fin 4) : Prop := ∃ n ∈ N, r (g * n) i j ≠ 0
section
variable {K G : Type} [Field K] [Group G] {r : G →* Matrix (Fin 4) (Fin 4) K} {N : Subgroup G}
end
end UpperTheory.V.AlgebraTools.RegFour


