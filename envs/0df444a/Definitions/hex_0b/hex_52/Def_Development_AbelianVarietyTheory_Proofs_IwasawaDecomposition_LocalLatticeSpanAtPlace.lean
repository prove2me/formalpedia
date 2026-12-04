-- Prove2me | Definitions.hex_0b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLatticeSpanAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLatticeSpanAtPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:33.510194+00:00
-- url     : https://prove2.me/theorems/0b52a7b3-e403-5f59-9a6a-63da88c75074
-- title:
--   Local Lattice Span At Place
-- statement:
--   Definitions and structural lemmas for Local Lattice Span At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalLatticeSpanAtPlace.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_2a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.BSpan
end GlobalTheory.Mem.BSpan


