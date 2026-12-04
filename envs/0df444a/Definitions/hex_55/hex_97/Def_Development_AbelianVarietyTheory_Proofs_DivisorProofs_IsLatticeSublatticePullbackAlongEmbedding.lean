-- Prove2me | Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbedding
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:32.813523+00:00
-- url     : https://prove2.me/theorems/5597072d-3a93-578a-b9b0-1c81c5f7e865
-- title:
--   Is Lattice Sublattice Pullback Along Embedding
-- statement:
--   Definitions and structural lemmas for Is Lattice Sublattice Pullback Along Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLatticeSublatticePullbackAlongEmbedding.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsBisRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
namespace GlobalTheory.PlaneSkew
end GlobalTheory.PlaneSkew


