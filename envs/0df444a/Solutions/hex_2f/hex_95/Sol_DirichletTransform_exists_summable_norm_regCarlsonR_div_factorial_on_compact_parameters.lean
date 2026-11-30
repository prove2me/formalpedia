-- Prove2me | solution 1 for DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:30.167083+00:00
-- url     : https://prove2.me/submissions/b1079230-f625-40ba-882e-89dd3a05178f

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Theorems.hex_ea.hex_88.Thm_DirichletTransform_exists_summable_norm_regCarlsonR_div_factorial_bounded_variables

set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (z : ι → ℂ) {K : Set (ι → ℂ)} (hK : IsCompact K) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K →
      ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ ≤ M n := by
  obtain ⟨M, hM, hbound⟩ := exists_summable_norm_regCarlsonR_div_factorial_bounded_variables hK
    (show 0 ≤ ∑ i, ‖z i‖ by positivity)
  exact ⟨M, hM, fun n b hb => hbound n b hb z le_rfl⟩
end DirichletTransform
