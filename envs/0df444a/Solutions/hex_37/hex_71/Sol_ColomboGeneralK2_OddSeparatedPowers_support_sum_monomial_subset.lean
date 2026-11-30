-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.support_sum_monomial_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:20.453274+00:00
-- url     : https://prove2.me/submissions/789a8c21-62f4-47d2-a2a1-10c82ac24c68

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m : Nat} (e : Fin m → Nat) (a : Fin m → ℝ) :
    (∑ j, Polynomial.monomial (e j) (a j)).support ⊆ Finset.univ.image e := by
  intro n hn
  rw [Polynomial.mem_support_iff] at hn
  by_contra hne
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hne
  have hcoeff : (∑ j, Polynomial.monomial (e j) (a j)).coeff n = 0 := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    exact hne j
  exact hn hcoeff
end ColomboGeneralK2.OddSeparatedPowers
