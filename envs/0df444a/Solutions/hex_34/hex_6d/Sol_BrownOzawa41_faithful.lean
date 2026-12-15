-- Prove2me | solution 1 for BrownOzawa41.faithful
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.430205+00:00
-- url     : https://prove2.me/submissions/41c4c4ed-03c6-42d8-ab62-1e5370798a7e

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
import Theorems.hex_e8.hex_6c.Thm_BrownOzawa41_parseval

section
noncomputable section
namespace BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

section Order
variable [PartialOrder A] [StarOrderedRing A]

theorem coefficient_bound (x : SkewMonoidAlgebra A G) (g : G) :
    x.coeff g * star (x.coeff g) ≤ expect (x * adj x) := by
  rw [parseval]
  by_cases hg : g ∈ x.support
  · exact Finset.single_le_sum (f := fun i => x.coeff i * star (x.coeff i))
      (fun i _ => mul_star_self_nonneg _) hg
  · have hz : x.coeff g = 0 := by simpa [mem_support_iff] using hg
    rw [hz, zero_mul]
    exact Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _

end Order
section Completion
variable {B : Type*} [CStarAlgebra B]

namespace FourierModel
variable (M : FourierModel G A B)

variable [PartialOrder A] [StarOrderedRing A]

variable [PartialOrder B] [StarOrderedRing B]

end FourierModel
end Completion
end BrownOzawa41
end

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable [PartialOrder A] [StarOrderedRing A]
theorem solution (x : SkewMonoidAlgebra A G) : expect (x * adj x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext g
    have he := le_antisymm ((coefficient_bound x g).trans h.le) (mul_star_self_nonneg _)
    have hz := (CStarRing.star_mul_self_eq_zero_iff (star (x.coeff g))).mp (by simpa using he)
    simpa using hz
  · rintro rfl; simp [expect]
