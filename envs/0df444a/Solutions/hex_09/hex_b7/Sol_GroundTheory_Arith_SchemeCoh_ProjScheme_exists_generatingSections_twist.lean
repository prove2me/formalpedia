-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjScheme.exists_generatingSections_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:09.342895+00:00
-- url     : https://prove2.me/submissions/2c4d5c7b-d356-4471-a2b1-cd2f182a0af5

import Mathlib
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
import Definitions.hex_37.hex_41.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Immersion
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Theorems.hex_f0.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_exists_generatingSections_of_pushforward
import Theorems.hex_3d.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_isCoherent_pushforward
import Theorems.hex_3d.hex_06.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_generatingSections_twist
import Theorems.hex_fe.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjScheme
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (i : X ⟶ projectiveSpace A n) [IsClosedImmersion i]
  [i.IsOver (Spec (.of A))]
omit [IsNoetherianRing A] [X.Over (Spec (.of A))] [i.IsOver (Spec (.of A))]
namespace GroundTheory.Arith.SchemeCoh.ProjScheme
theorem _root_.solution (F : X.Modules) (hF : IsCoherent F) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∃ σ : (twist i F q).GeneratingSections, σ.IsFiniteType := by
  have := hF.1
  obtain ⟨q₀, hq₀⟩ := ProjSpace.exists_generatingSections_twist _ (isCoherent_pushforward i hF)
  refine ⟨q₀, fun q hq => ?_⟩
  obtain ⟨σ, hσ⟩ := hq₀ q hq
  exact exists_generatingSections_of_pushforward i (twist i F q)
    (exists_generatingSections_of_iso (pushforwardTwistIso i F q) ⟨σ, hσ⟩)
end GroundTheory.Arith.SchemeCoh.ProjScheme
