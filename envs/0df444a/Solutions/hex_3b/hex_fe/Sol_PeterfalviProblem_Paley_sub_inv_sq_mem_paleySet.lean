-- Prove2me | solution 1 for PeterfalviProblem.Paley.sub_inv_sq_mem_paleySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:38.184955+00:00
-- url     : https://prove2.me/submissions/ab3d0e1b-5887-4130-b810-f9240cb2acc9

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
namespace PeterfalviProblem.Paley
theorem _root_.solution (h30 : (3 : F) = 0) (hnegsq : ¬ IsSquare (-1 : F)) {u : Fˣ}
    (hu : u ^ 2 ≠ 1) : ((u : F) - (u : F)⁻¹) ^ 2 ∈ paleySet F := by
  have hu0 : (u : F) ≠ 0 := u.ne_zero
  have hinv : (u : F) * (u : F)⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hsucc : ((u : F) - (u : F)⁻¹) ^ 2 + 1 = ((u : F) + (u : F)⁻¹) ^ 2 := by
    linear_combination (-4 : F) * hinv - h30
  refine ⟨?_, ⟨_, pow_two _⟩, ?_, ?_⟩
  · -- `u - u⁻¹ = 0` would give `u² = 1`
    intro hzero
    refine hu (Units.ext ?_)
    have hstep : (u : F) - (u : F)⁻¹ = 0 := by
      simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
    have hone : (u : F) * (u : F) = 1 := by linear_combination (u : F) * hstep + hinv
    push_cast
    linear_combination hone
  · -- `u + u⁻¹ = 0` would make `-1` a square
    rw [hsucc]
    intro hzero
    refine hnegsq ⟨(u : F), ?_⟩
    have hsum : (u : F) + (u : F)⁻¹ = 0 := by
      simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
    linear_combination -(u : F) * hsum + hinv
  · exact hsucc ▸ ⟨_, pow_two _⟩
end PeterfalviProblem.Paley
