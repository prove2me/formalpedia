-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.isEquivalent_add_pow
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-28T04:41:50.162254+00:00
-- url     : https://prove2.me/submissions/b22fcdf4-9c8d-43bb-a8ca-a6c78fe15565

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D j : ℕ) :
    (fun n : ℕ => ((n : ℝ) + j) ^ D) ~[atTop] fun n : ℕ => (n : ℝ) ^ D := by
  have h1 : (fun _n : ℕ => (j : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
    have : (fun _n : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
      rw [isLittleO_one_left_iff]
      simpa [Real.norm_eq_abs] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).congr' (Eventually.of_forall fun n => by simp)
    simpa using this.const_mul_left (j : ℝ)
  have h2 := (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)) (l := atTop)).add_isLittleO h1
  exact h2.pow D
end ReciprocityTheory.GeometryOfNumbersTheory
