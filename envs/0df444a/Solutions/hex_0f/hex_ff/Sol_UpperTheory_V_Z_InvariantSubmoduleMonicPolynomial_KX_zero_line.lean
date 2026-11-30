-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.zero_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:19.534553+00:00
-- url     : https://prove2.me/submissions/20be2513-07dc-408c-aa3e-ab6e0762cf63

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution (J : ℝ → ℂ) (hJ : Continuous J) (h : ∀ β : ℝ → ℂ, Continuous β → HasCompactSupport β →
    ∫ t, conj (β t * Complex.exp ((2 * t : ℝ) : ℂ)) * J t
      ∂(volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Real.exp (-4 * t))) = 0) (t₀ : ℝ) : J t₀ = 0 := by
  by_contra h0
  obtain ⟨b, hb1, -, hbc, hb⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := t₀)) isClosed_empty
    (disjoint_empty _)
  have hs : HasCompactSupport fun t => (b t : ℂ) * J t := (hbc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right
  have := h (fun t => b t * J t) (by fun_prop) hs
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at this
  have e : ∀ t, (ENNReal.ofReal (Real.exp (-4 * t))).toReal • (conj ((b t : ℂ) * J t * Complex.exp ((2 * t : ℝ) : ℂ)) * J t) =
      ((b t * (Real.exp (-4 * t) * Real.exp (2 * t) * Complex.normSq (J t)) : ℝ) : ℂ) := by
    intro t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Complex.ofReal_exp, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.real_smul]
    simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  simp only [e] at this
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  have hn := Complex.continuous_normSq
  refine ne_of_gt (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := t₀)
    (f := fun t => b t * (Real.exp (-4 * t) * Real.exp (2 * t) * Complex.normSq (J t))) (by fun_prop) hbc.mul_right
    (fun t => mul_nonneg (hb t).1 (mul_nonneg (by positivity) (Complex.normSq_nonneg _))) ?_) this
  have : b t₀ = 1 := hb1 rfl
  rw [this, one_mul]
  exact mul_ne_zero (by positivity) (by simpa using h0)
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
