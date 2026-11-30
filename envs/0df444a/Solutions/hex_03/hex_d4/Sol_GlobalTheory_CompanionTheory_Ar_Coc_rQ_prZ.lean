-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.rQ_prZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:39.516516+00:00
-- url     : https://prove2.me/submissions/e01dabe4-82d2-40e0-ac72-55aa3f4519ec

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Theorems.hex_b8.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Coc_rQ_pb
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Coc_rQ_fst
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable {X0 : Scheme.{0}} (G : Over X0) [GrpObj G] {k : Type} [Field k] (x : Sp k ⟶ X0)
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution {B : Type} [CommRing B] [Algebra k B] (p : ℕ) (z : overAt x B ⟶ G) :
    rQ G x p z ≫ prZ G x p =
      spMap ((inR (k := k) B p : B →ₐ[k] Jet B Unit p) : B →+* Jet B Unit p) ≫ xkZ G x z := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, prZ_fst, xkZ_fst, rQ_pb]
  · rw [Category.assoc, Category.assoc, prZ_snd, xkZ_snd, ← Category.assoc, rQ_fst]
    exact (spMap_comp_alg (S := k) _).trans (spMap_comp_alg (S := k) _).symm
end GlobalTheory.CompanionTheory.Ar.Coc
