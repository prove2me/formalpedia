-- Prove2me | Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:00.540053+00:00
-- url     : https://prove2.me/theorems/33cd0a3f-7429-504e-9570-50eb83a7db87
-- title:
--   PSection Order At Point
-- statement:
--   Definitions and structural lemmas for PSection Order At Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace SectionOrderAtPoint
section Core
universe v
variable {R : Type*} [CommRing R]
def mulIdeal (W I : Ideal R) (f : R) : (R ⧸ (W ⊔ I)) →ₗ[R] (R ⧸ (W ⊔ Ideal.span {f} * I)) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R f) fun x hx => by
    have h : Ideal.span {f} * (W ⊔ I) ≤ W ⊔ Ideal.span {f} * I := by
      rw [Ideal.mul_sup]
      exact sup_le_sup_right Ideal.mul_le_right _
    exact h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hx)
theorem sup_mul_le (W I : Ideal R) (f : R) : W ⊔ Ideal.span {f} * I ≤ W ⊔ Ideal.span {f} :=
  sup_le_sup_left Ideal.mul_le_left W
def powIdeal (a b : R) (n : ℕ) : Ideal R :=
  Ideal.span (Set.range fun i : Fin (n + 1) => a ^ (i : ℕ) * b ^ (n - i))
end Core
section Relation
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end Relation
end SectionOrderAtPoint
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


