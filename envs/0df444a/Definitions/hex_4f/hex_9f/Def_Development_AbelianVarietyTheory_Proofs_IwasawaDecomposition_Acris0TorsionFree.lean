-- Prove2me | Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:37:09.51528+00:00
-- url     : https://prove2.me/theorems/4f9f21c3-eacb-5dc5-9b68-193c34cee28a
-- title:
--   Acris0 Torsion Free
-- statement:
--   Definitions and structural lemmas for Acris0 Torsion Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Acris0TorsionFree.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.PrincipalCompletion
variable {R : Type} [CommRing R] (a : R)
end GlobalTheory.PrincipalCompletion
namespace GlobalTheory.MemLoc
end GlobalTheory.MemLoc


