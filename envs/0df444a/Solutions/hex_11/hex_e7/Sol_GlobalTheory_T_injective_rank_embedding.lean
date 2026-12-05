-- Prove2me | solution 1 for GlobalTheory.T.injective_rank_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:49:44.788033+00:00
-- url     : https://prove2.me/submissions/afb052d0-14ce-4dd9-9f96-14ff5cefa2d3

import Mathlib
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_75.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbeddingStatement
import Theorems.hex_da.hex_27.Thm_GlobalTheory_CharPair_embR_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ), Function.Injective (embR P Q R h k) := by
  first | exact @GlobalTheory.CharPair.embR_injective | exact GlobalTheory.CharPair.embR_injective | (intros; apply GlobalTheory.CharPair.embR_injective <;> assumption)
