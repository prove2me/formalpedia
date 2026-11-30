-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_le_and_coeff_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:24:44.186036+00:00
-- url     : https://prove2.me/submissions/d3edc225-8529-45df-99a8-3e52cc0b5000

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_6e.hex_5e.Thm_Nikodym_LowerBound_natDegree_lowerPoly_le
import Theorems.hex_03.hex_92.Thm_Nikodym_LowerBound_coeff_lowerPoly
import Theorems.hex_dd.hex_10.Thm_Nikodym_LowerBound_natDegree_C_mul_choosePoly_le
import Theorems.hex_cd.hex_22.Thm_Nikodym_LowerBound_coeff_C_mul_choosePoly
import Theorems.hex_0c.hex_12.Thm_Nikodym_LowerBound_eventually_between_of_eventually_bounds
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono
import Theorems.hex_2a.hex_84.Thm_Polynomial_coeff_le_coeff_of_eventually_le
import Theorems.hex_75.hex_4d.Thm_Polynomial_natDegree_le_of_eventually_between


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).natDegree ≤ quotDim I ∧
      (affineHilbertPoly I).coeff (quotDim I) = (Δ : ℚ) / (quotDim I).factorial := by
  have h := eventually_between_of_eventually_bounds hlow hup
  have h₁ := natDegree_lowerPoly_le (quotDim I) e
  have h₂ := natDegree_C_mul_choosePoly_le Δ (quotDim I)
  have hle := natDegree_le_of_eventually_between h₁ h₂ h
  refine ⟨hle, le_antisymm ?_ ?_⟩
  · rw [← coeff_C_mul_choosePoly Δ (quotDim I)]
    exact coeff_le_coeff_of_eventually_le hle h₂ (h.mono fun _ ht ↦ ht.2)
  · rw [← coeff_lowerPoly (quotDim I) e]
    exact coeff_le_coeff_of_eventually_le h₁ hle (h.mono fun _ ht ↦ ht.1)
end Nikodym.LowerBound
