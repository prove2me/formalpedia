-- Prove2me | Definitions.hex_84.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RealDoublingNorm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RealDoublingNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T17:40:01.576951+00:00
-- url     : https://prove2.me/theorems/844ddf46-f251-5451-9bab-5eb93b602c29
-- title:
--   Real Doubling Norm
-- statement:
--   Definitions and structural lemmas for Real Doubling Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RealDoublingNorm.lean

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_e0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCartanDecompositionStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDetStatement
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitaryStatement
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArchStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RealDoubling
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
end GlobalTheory.RealDoubling


