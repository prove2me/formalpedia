-- Prove2me | solution 1 for GlobalTheory.T.prime_chart_existsUnique_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:40:43.562875+00:00
-- url     : https://prove2.me/submissions/f2aaa48e-9304-423c-9bf1-8b4f2060da8e

import Mathlib
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Theorems.hex_52.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_chart_point_of_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [Algebra o Ω] (κ : Type) (x : κ → Ω), CoordTie o ξ x → ∀ (c : κ), x c ≠ 0 → ∀ I : Ideal (Algebra.adjoin o (Set.range fun j => x j / x c)), I.IsPrime → ∃! p : Cpt ξ, InChart ξ x c p ∧ ∀ s : Algebra.adjoin o (Set.range fun j => x j / x c), s ∉ I ↔ unitAt ξ p (s : Ω) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.chart_point_of_prime | exact GlobalTheory.CompanionTheory.Ar.chart_point_of_prime | (intros; apply GlobalTheory.CompanionTheory.Ar.chart_point_of_prime <;> assumption)
end _root_.GlobalTheory.T
