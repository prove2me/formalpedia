-- Prove2me | solution 1 for LownerHeinzCore.OperatorConvex.eq_zero_of_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:34:28.457174+00:00
-- url     : https://prove2.me/submissions/55b0eef7-7ade-42d5-946b-930e11f89426

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
section
open CFC
namespace LownerHeinzCore
universe u
variable {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] in
private lemma not_sa (z : ℂ) (hz : z.im ≠ 0) :
    ¬ IsSelfAdjoint (algebraMap ℂ 𝓐 z) := by
  intro h
  have hstar : star z = z := (FaithfulSMul.algebraMap_injective ℂ 𝓐) (by
    simpa only [Algebra.algebraMap_eq_smul_one, star_smul, star_one] using h.star_eq)
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  exact hz (by linarith)
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐] in
private lemma combo (a b : ℂ) (t : ℝ) :
    (1 - t) • algebraMap ℂ 𝓐 a + t • algebraMap ℂ 𝓐 b =
      algebraMap ℂ 𝓐 ((1 - t) • a + t • b) := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_assoc, add_smul]
end LownerHeinzCore
namespace LownerHeinzCore
universe u
open scoped ComplexOrder
end LownerHeinzCore
namespace LownerHeinzTheorem
universe u
end LownerHeinzTheorem
end

set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
variable {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_17
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_21
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_22
namespace LownerHeinzCore
namespace OperatorConvex
theorem _root_.solution {f : ℝ → ℝ}
    (hf : OperatorConvex (𝓐 := 𝓐) f) : ∀ x, f x = 0 := by
  intro x
  have hplus := not_sa (𝓐 := 𝓐) ((x : ℂ) + Complex.I) (by simp)
  have hminus := not_sa (𝓐 := 𝓐) ((x : ℂ) - Complex.I) (by simp)
  have htwo := not_sa (𝓐 := 𝓐) ((x : ℂ) + 2 * Complex.I) (by simp)
  have havg : (1 - (1 / 2 : ℝ)) • ((x : ℂ) + Complex.I) +
      (1 / 2 : ℝ) • ((x : ℂ) - Complex.I) = (x : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have havg' : (1 - (1 / 2 : ℝ)) • (x : ℂ) +
      (1 / 2 : ℝ) • ((x : ℂ) + 2 * Complex.I) = (x : ℂ) + Complex.I := by
    apply Complex.ext <;> simp; ring
  have hreal : algebraMap ℂ 𝓐 (x : ℂ) = algebraMap ℝ 𝓐 x := by
    exact IsScalarTower.algebraMap_apply ℝ ℂ 𝓐 x |>.symm
  have hupper := hf (A := algebraMap ℂ 𝓐 ((x : ℂ) + Complex.I))
    (B := algebraMap ℂ 𝓐 ((x : ℂ) - Complex.I)) (t := 1 / 2) (by norm_num) (by norm_num)
  dsimp only [cfcR] at hupper
  rw [combo, havg, hreal, cfc_algebraMap,
    cfc_apply_of_not_predicate _ hplus, cfc_apply_of_not_predicate _ hminus] at hupper
  simp only [smul_zero, add_zero] at hupper
  have hlower := hf (A := algebraMap ℂ 𝓐 (x : ℂ))
    (B := algebraMap ℂ 𝓐 ((x : ℂ) + 2 * Complex.I)) (t := 1 / 2) (by norm_num) (by norm_num)
  dsimp only [cfcR] at hlower
  rw [combo, havg', cfc_apply_of_not_predicate _ hplus,
    cfc_apply_of_not_predicate _ htwo, hreal, cfc_algebraMap] at hlower
  have hlower' : 0 ≤ algebraMap ℝ 𝓐 (f x) := by
    have := smul_le_smul_of_nonneg_left hlower (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num [smul_smul] at this ⊢
    exact this
  exact (FaithfulSMul.algebraMap_injective ℝ 𝓐) (by
    simpa using le_antisymm hupper hlower')
end OperatorConvex
end LownerHeinzCore
