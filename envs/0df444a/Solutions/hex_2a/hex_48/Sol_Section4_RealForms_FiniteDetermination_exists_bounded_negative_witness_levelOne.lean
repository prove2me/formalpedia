-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.exists_bounded_negative_witness_levelOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:58:47.066469+00:00
-- url     : https://prove2.me/submissions/1e832bac-ed8a-4b0a-a6bd-8dd8e0fb972f

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_e0.hex_2a.Thm_Section4_RealForms_FiniteDetermination_exists_nonnegativity_bound_levelOne

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      (∃ n, NormalizedRealModularForm.coeff f n < 0) →
        ∃ n, 1 ≤ n ∧ n ≤ N ∧ NormalizedRealModularForm.coeff f n < 0 := by
  obtain ⟨N, hN⟩ := exists_nonnegativity_bound_levelOne k hkpos hk4
  refine ⟨N, ?_⟩
  intro f hnegative
  by_contra hbounded
  have hinitial : ∀ n, 1 ≤ n → n ≤ N →
      0 ≤ NormalizedRealModularForm.coeff f n := by
    intro n hnpos hnN
    exact le_of_not_gt fun hnneg ↦ hbounded ⟨n, hnpos, hnN, hnneg⟩
  have hall := hN f hinitial
  obtain ⟨n, hn⟩ := hnegative
  exact (not_lt_of_ge (hall n)) hn
end Section4.RealForms.FiniteDetermination
