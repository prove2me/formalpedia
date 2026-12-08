-- Prove2me | Definitions.hex_ec.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacian
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T05:58:33.85363+00:00
-- url     : https://prove2.me/theorems/ecbd98eb-d36f-524f-ab61-4b76fea4f59c
-- title:
--   Exists Elliptic Reproducing Test Function Laplacian
-- statement:
--   Definitions and structural lemmas for Exists Elliptic Reproducing Test Function Laplacian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEllipticReproducingTestFunctionLaplacian.lean

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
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
namespace GlobalTheory.HCParam
section Local
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end Local
end GlobalTheory.HCParam
noncomputable section
namespace GlobalTheory.HCParam
section Degenerate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end Degenerate
end GlobalTheory.HCParam
noncomputable section
namespace GlobalTheory.HCParam
section Transpose
variable {E : Type} [Field E] [NumberField E] {a : ℕ} (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]
def Transposable (T : (Lie E a → ℂ) → Lie E a → ℂ) : Prop :=
  (∀ G, ContDiffOn ℝ ∞ G (invSet E a) → ContDiffOn ℝ ∞ (T G) (invSet E a)) ∧
    ∀ β, IsTest (invSet E a) β → ∃ γ, IsTest (invSet E a) γ ∧
      ∀ G, ContDiffOn ℝ ∞ G (invSet E a) → ∫ y, β y * T G y ∂ν = ∫ y, γ y * G y ∂ν
end Transpose
end GlobalTheory.HCParam
noncomputable section
namespace GlobalTheory.HCParam
end GlobalTheory.HCParam


