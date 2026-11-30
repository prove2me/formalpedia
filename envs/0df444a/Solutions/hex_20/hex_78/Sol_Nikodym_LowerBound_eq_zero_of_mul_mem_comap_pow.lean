-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_mul_mem_comap_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:33:02.320396+00:00
-- url     : https://prove2.me/submissions/14c85db7-a6b3-4bd5-ae9d-90ffc585a881

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_31.hex_c1.Thm_Nikodym_LowerBound_eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt
import Theorems.hex_0d.hex_68.Thm_Nikodym_LowerBound_mem_pointIdeal_pow_of_mul_mem
import Theorems.hex_e3.hex_d8.Thm_Nikodym_LowerBound_eq_zero_of_dehom_eq_zero
import Theorems.hex_9b.hex_ab.Thm_Nikodym_LowerBound_totalDegree_dehom_le
import Theorems.hex_3b.hex_f4.Thm_Nikodym_LowerBound_pointIdeal_isPrime


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t Δ : ℕ} (hΔ : 0 < Δ) {a : Fin k → K}
    {c s : MvPolynomial (Fin (k + 1)) K} (hc : dehom c ∉ pointIdeal a)
    (hs : s.IsHomogeneous (t * Δ))
    (h : (c * c) ^ Δ * s ∈ ((pointIdeal a ^ (t + 1)).comap dehom) ^ Δ) : s = 0 := by
  have h1 : dehom ((c * c) ^ Δ * s) ∈ pointIdeal a ^ ((t + 1) * Δ) := by
    have := Ideal.mem_map_of_mem dehom h
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective _ dehom_surjective, ← pow_mul] at this
  rw [map_mul, map_pow, map_mul, mul_comm ((dehom c * dehom c) ^ Δ)] at h1
  have h2 : dehom s ∈ pointIdeal a ^ ((t + 1) * Δ) := by
    refine mem_pointIdeal_pow_of_mul_mem (by positivity) h1 fun hmem ↦ hc ?_
    exact ((pointIdeal_isPrime a).mem_or_mem
      ((pointIdeal_isPrime a).mem_of_pow_mem _ hmem)).elim id id
  have h3 : (dehom s).totalDegree < (t + 1) * Δ :=
    (totalDegree_dehom_le hs).trans_lt (by nlinarith)
  exact eq_zero_of_dehom_eq_zero hs (eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt h2 h3)
end Nikodym.LowerBound
