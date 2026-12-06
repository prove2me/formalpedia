-- Prove2me | Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:51.62231+00:00
-- url     : https://prove2.me/theorems/b174b029-07c5-5989-8be5-d19230e4d3ff
-- title:
--   Levi Embedding Hyperbolic First
-- statement:
--   Definitions and structural lemmas for Levi Embedding Hyperbolic First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicFirst.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
namespace GlobalTheory.LeviHC.FrameInv
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def idx (n₁ : ℕ) : Fin (1 + n₁ + 1) → Fin n₁ ⊕ Fin 2 :=
  Fin.addCases (Fin.addCases (fun _ => Sum.inr 0) fun k => Sum.inl k) fun _ => Sum.inr 1
variable [NumberField F] [NumberField E]
end GlobalTheory.LeviHC.FrameInv
end


