-- Prove2me | solution 1 for GlobalTheory.T.lie_lattice_range_of_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:32:43.111194+00:00
-- url     : https://prove2.me/submissions/107a9f51-0685-4e0a-861c-ff6a992fc53c

import Mathlib
import Definitions.hex_7e.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeRangeOfStalk
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_a0.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeRangeOfStalkStatement
import Theorems.hex_79.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_lat_eq_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (h : IsCptGen ξ) (G : Over X) [GrpObj G] (E : Type) [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) (p : Cpt ξ) (Ep : Type) [AddCommGroup Ep] [Module (regAt ξ p) Ep] (Mp : LieModel G (regPt h p) Ep) (j : Ep →ₗ[regAt ξ p] E), (∀ e, (M.pt (j e)).left = spMap (dualMap (algebraMap (regAt ξ p) Ω)) ≫ (Mp.pt e).left) → (M.lat p : Set E) = Set.range j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.LieStalk.lat_eq_range | exact GlobalTheory.CompanionTheory.Ar.LieStalk.lat_eq_range | (intros; apply GlobalTheory.CompanionTheory.Ar.LieStalk.lat_eq_range <;> assumption)
end _root_.GlobalTheory.T
