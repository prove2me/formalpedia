-- Prove2me | Definitions.hex_41.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:26:53.880695+00:00
-- url     : https://prove2.me/theorems/415eb9b1-693f-5d59-9483-a09ba85b8d28
-- title:
--   Graph Element Iwasawa Split Place
-- statement:
--   Definitions and structural lemmas for Graph Element Iwasawa Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaSplitPlace.lean

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
namespace GlobalTheory.GraphIwSplit
end GlobalTheory.GraphIwSplit


