-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_lowerPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:38:50.015787+00:00
-- url     : https://prove2.me/submissions/4db7dec7-6533-4bec-8365-ec96b62d8cde

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_e4.hex_f6.Thm_Nikodym_LowerBound_leadingCoeff_choosePoly
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly
import Theorems.hex_1c.hex_f3.Thm_Polynomial_leadingCoeff_comp_X_sub_C
import Theorems.hex_12.hex_88.Thm_Polynomial_natDegree_comp_X_sub_C


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) :
    (lowerPoly k e).coeff k = (Δ : ℚ) / k.factorial := by
  rw [lowerPoly, finsetSum_coeff]
  have h : ∀ i : Fin Δ, ((choosePoly k).comp (X - C (e i : ℚ))).coeff k = (k.factorial : ℚ)⁻¹ := by
    intro i
    have h := leadingCoeff_comp_X_sub_C (choosePoly k) (e i : ℚ)
    rwa [leadingCoeff, natDegree_comp_X_sub_C, natDegree_choosePoly, leadingCoeff_choosePoly] at h
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]
end Nikodym.LowerBound
