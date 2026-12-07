-- Prove2me | solution 1 for GlobalTheory.T.isProper_of_infinitely_many_large_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:07.832061+00:00
-- url     : https://prove2.me/submissions/a255f354-4e47-47b2-8c99-4812d2186bfa

import Mathlib
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCounts
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_4f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCountsStatement
import Theorems.hex_3d.hex_8c.Thm_GlobalTheory_properOfInfinitelyManyLargeTorsionCounts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G], GlobalTheory.SS.SmConn G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ C : ℕ, {m : ℕ | (m : k) ≠ 0 ∧ ∃ s : Finset (𝟙_ (Over (Sp k)) ⟶ G), (∀ x ∈ s, x ^ m = 1) ∧ m ^ (2 * g) ≤ C * s.card}.Infinite → IsProper G.hom := by
  first | exact @GlobalTheory.properOfInfinitelyManyLargeTorsionCounts | exact GlobalTheory.properOfInfinitelyManyLargeTorsionCounts | (intros; apply GlobalTheory.properOfInfinitelyManyLargeTorsionCounts <;> assumption)
end _root_.GlobalTheory.T
