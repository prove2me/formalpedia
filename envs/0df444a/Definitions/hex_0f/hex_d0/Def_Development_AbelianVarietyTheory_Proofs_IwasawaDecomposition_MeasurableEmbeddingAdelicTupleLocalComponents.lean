-- Prove2me | Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:17:54.348131+00:00
-- url     : https://prove2.me/theorems/0fd0d742-b535-55c5-9582-be8295ed0290
-- title:
--   Measurable Embedding Adelic Tuple Local Components
-- statement:
--   Definitions and structural lemmas for Measurable Embedding Adelic Tuple Local Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurableEmbeddingAdelicTupleLocalComponents.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeGlue
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
  {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
end Coord
section Adele
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) {n M : ℕ}
end Adele
end GlobalTheory.GaugeGlue


