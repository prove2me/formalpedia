-- Prove2me | solution 1 for Nikodym.Scaffold.base_sub_base_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:38.795994+00:00
-- url     : https://prove2.me/submissions/a422dc5b-3f7d-44e4-9ff4-d16e6fa873c2

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (w w' : Fin k → R) (i : Fin k) (h : ∀ j, i < j → w' j = w j) :
    base n q k w' - base n q k w = prefixSum n q k w' i - prefixSum n q k w i := by
  unfold base prefixSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Finset.mem_Iic, not_le] at hj
  rw [h j hj, sub_self]
end Nikodym.Scaffold
