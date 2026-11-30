-- Prove2me | Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedOrbitSumEqPairOrbitSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedOrbitSumEqPairOrbitSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:10.048552+00:00
-- url     : https://prove2.me/theorems/01774eea-8938-53d4-a94a-9f306945156d
-- title:
--   Weighted Orbit Sum Eq Pair Orbit Sum
-- statement:
--   Definitions and structural lemmas for Weighted Orbit Sum Eq Pair Orbit Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedOrbitSumEqPairOrbitSum.lean

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
namespace GlobalTheory.OrbitUnfold
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
end GlobalTheory.OrbitUnfold
namespace GlobalTheory.OrbitUnfold
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
end GlobalTheory.OrbitUnfold


