-- Prove2me | solution 1 for GlobalTheory.T.adelicLine_degree_invariant_finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:37:00.23121+00:00
-- url     : https://prove2.me/submissions/efeeb93d-7dd6-4ece-86ba-947f522a26a0

import Mathlib
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineDegreeInvariantFiniteExtension
import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineDegreeInvariantFiniteExtensionStatement
import Theorems.hex_53.hex_6e.Thm_GlobalTheory_FlatLine_lineDeg_descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module GlobalTheory.FlatLine
set_option maxHeartbeats 1000000
theorem solution : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (π : HeightOneSpectrum (𝓞 k') → HeightOneSpectrum (𝓞 k)) (ε : HeightOneSpectrum (𝓞 k') → ℕ), (∀ 𝔓 (z : k), 𝔓.valuation k' (algebraMap k k' z) = (π 𝔓).valuation k z ^ ε 𝔓) → ∀ (r : (k →+* ℂ) → ℝ) (ρ : HeightOneSpectrum (𝓞 k) → ℝ), (Function.support fun 𝔓 => (ε 𝔓 : ℝ) * ρ (π 𝔓)).Finite → (Function.support ρ).Finite ∧ lineDeg r ρ = lineDeg (fun s : k' →+* ℂ => r (s.comp (algebraMap k k'))) (fun 𝔓 => (ε 𝔓 : ℝ) * ρ (π 𝔓)) := by
  first | exact @GlobalTheory.FlatLine.lineDeg_descent | exact GlobalTheory.FlatLine.lineDeg_descent | (intros; apply GlobalTheory.FlatLine.lineDeg_descent <;> assumption)
