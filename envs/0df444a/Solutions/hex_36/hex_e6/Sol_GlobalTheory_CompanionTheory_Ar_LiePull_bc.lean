-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LiePull.bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:20:37.26314+00:00
-- url     : https://prove2.me/submissions/0f426bc9-d6ce-4327-972f-b17cd0f523dc

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOverLocalRingStatement
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_T_lie_model_base_change_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LiePull
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.CompanionTheory.Ar.LiePull
theorem _root_.solution {G : Over S} [GrpObj G] (hs : Smooth G.hom) (f : R →+* R') (x : Sp R ⟶ S) (y : Sp R' ⟶ S)
    (hy : Spec.map (CommRingCat.ofHom f) ≫ x = y) {E E' : Type} [AddCommGroup E] [Module R E] [AddCommGroup E']
    [Module R' E'] (M : LieModel G x E) (M' : LieModel G y E') {n : ℕ} (b : Module.Basis (Fin n) R E)
    (b' : Fin n → E')
    (hb : ∀ k, (M'.pt (b' k)).left = Spec.map (CommRingCat.ofHom (dualMap f)) ≫ (M.pt (b k)).left) :
    LinearIndependent R' b' ∧ Submodule.span R' (Set.range b') = ⊤ := by
  subst hy
  letI := f.toAlgebra
  obtain ⟨j, hj, -, hsp⟩ := GlobalTheory.T.lie_model_base_change_map S G R R' x E E' M M'
  have e : (fun k => j (b k)) = b' :=
    funext fun k => M'.inj (Over.OverMorphism.ext ((hj _).trans (hb k).symm))
  have := hsp hs n b
  rwa [e] at this
end GlobalTheory.CompanionTheory.Ar.LiePull
