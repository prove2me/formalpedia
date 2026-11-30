-- Prove2me | solution 1 for GlobalTheory.LKTrip.HTGroup.span_real_embedding_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:15.185139+00:00
-- url     : https://prove2.me/submissions/5cd13e0a-788d-4b1e-99d0-b4368edffefb

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbOverSumInjective
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEmbeddingEqTop
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ff.hex_c9.Thm_GlobalTheory_EmbeddingRangeSpanTop_span_range_embedding_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup
namespace GlobalTheory.LKTrip.HTGroup
theorem _root_.solution (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] :
    Submodule.span ℝ (Set.range fun (a : F) (v : InfinitePlace F) => v.embedding a) = ⊤ := by
  first
  | exact @_root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top
  | exact _root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top
  | (apply _root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top <;> assumption)
  | (intros; apply _root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top <;> assumption)
  | (intros; apply @_root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top ..)
end GlobalTheory.LKTrip.HTGroup
