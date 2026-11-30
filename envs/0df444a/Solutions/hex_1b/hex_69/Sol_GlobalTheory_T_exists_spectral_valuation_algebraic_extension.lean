-- Prove2me | solution 1 for GlobalTheory.T.exists_spectral_valuation_algebraic_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:41.776913+00:00
-- url     : https://prove2.me/submissions/9e9d46f1-cbe9-4a23-99a1-e0985dee5a73

import Mathlib
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtension
import Definitions.hex_b4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtensionStatement
import Theorems.hex_7b.hex_3a.Thm_GlobalTheory_exists_spectralValuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (f : AbsoluteValue K ℝ), IsNonarchimedean f → f.IsNontrivial → CompleteSpace (WithAbs f) → ∃ v : Valuation Ω ℝ≥0, (∀ x : K, (v (algebraMap K Ω x) : ℝ) = f x) ∧ ∀ x : Ω, v x ≤ 1 ↔ ∀ i, f ((minpoly K x).coeff i) ≤ 1 := by
  first | exact @GlobalTheory.exists_spectralValuation | exact GlobalTheory.exists_spectralValuation | (intros; apply GlobalTheory.exists_spectralValuation <;> assumption)
end _root_.GlobalTheory.T
