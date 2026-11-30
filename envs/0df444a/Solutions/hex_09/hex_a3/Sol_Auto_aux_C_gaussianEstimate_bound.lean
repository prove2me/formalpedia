-- Prove2me | solution 1 for Auto.aux_C_gaussianEstimate_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:00.656765+00:00
-- url     : https://prove2.me/submissions/757de703-6aad-4c5a-913b-61249ed2781f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow
public import Theorems.hex_de.hex_04.Thm_Auto_aux_exp_pi_lt_128
public import Theorems.hex_4d.hex_52.Thm_Auto_aux_C_gaussianEstimate_zero
public import Theorems.hex_9e.hex_3c.Thm_Auto_aux_gaussianEstimate_sum_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    C_gaussianEstimate n ≤ (2 : ℝ) ^ (7 * (n + 1) ^ 2) := by
  by_cases hn : n = 0
  · subst n
    exact aux_C_gaussianEstimate_zero
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hcard : ((n / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (le_trans (by omega : n / 2 + 1 ≤ n + 1)
        (aux_nat_le_two_pow (n + 1)))
    unfold C_gaussianEstimate
    calc
      Real.exp Real.pi *
          ∑ k ∈ Finset.range (n / 2 + 1),
            (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
              (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
          Real.exp Real.pi *
            (((n / 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n ^ 2 + 3 * n)) := by
              gcongr
              exact aux_gaussianEstimate_sum_bound n
      _ ≤ (2 : ℝ) ^ 7 * ((2 : ℝ) ^ (n + 1) *
          (2 : ℝ) ^ (n ^ 2 + 3 * n)) := by
        gcongr
        exact le_of_lt aux_exp_pi_lt_128
      _ = (2 : ℝ) ^ (n ^ 2 + 4 * n + 8) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ (2 : ℝ) ^ (7 * (n + 1) ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
end Auto
