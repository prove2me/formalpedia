-- Prove2me | Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:30:52.742246+00:00
-- url     : https://prove2.me/theorems/9e64ebb1-d200-48b7-ac56-34d298a95877
-- title:
--   Pairing Omega Prime Z
-- statement:
--   Definitions and structural lemmas for Pairing Omega Prime Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')
def omp : S.V := ∑ b, (Zhat F F').adjugate b (Fin.last r) • F'.fvec b
def yv : S.V := T • omp F F' + Dl F F' (r + 1) • F.z
end Formalism.L2.SG.NGCut.NormalVectorPairings


