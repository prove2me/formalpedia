-- Prove2me | Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:05:33.679852+00:00
-- url     : https://prove2.me/theorems/f7752e8e-84d0-5895-99ba-2b85500e7a73
-- title:
--   Casimir Gl Factor Embedding Mem Capelli Algebra
-- statement:
--   Definitions and structural lemmas for Casimir Gl Factor Embedding Mem Capelli Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirGlFactorEmbeddingMemCapelliAlgebra.lean

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CasCentre
open Finset Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
def pS {n : ℕ} (s : Finset (Fin n)) : ℂ[X] := ∏ l ∈ s, (X - C ((l : ℕ) : ℂ))
end GlobalTheory.CasCentre


