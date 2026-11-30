-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.Isomove.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:47.153349+00:00
-- url     : https://prove2.me/submissions/27fc22d7-f5a0-4925-810a-87e604159be0

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Theorems.hex_42.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_mul
import Theorems.hex_d4.hex_03.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_tan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
open PositivityTheory.UnitarySelfGeneration.Isomove
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
  {g : X ⟶ X'} {ψ : G.left ⟶ G'.left} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω ⟶ X'}
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.UnitarySelfGeneration.Isomove
theorem _root_.solution (hφ : IsGrpPullback G' G f φ) (hψ : IsGrpPullback G G' g ψ) (fg : f ≫ g = 𝟙 _)
    (φψ : φ ≫ ψ = 𝟙 _) (hξ : ξ' ≫ f = ξ) (M : LieModel G ξ V) [Mono ψ] :
    ∃ M' : LieModel G' ξ' V, ∀ e, (M.pt e).left ≫ ψ = (M'.pt e).left := by
  have hξg : ξ ≫ g = ξ' := by rw [← hξ, Category.assoc, fg, Category.comp_id]
  have hy : (Spec.map (CommRingCat.ofHom (algebraMap Ω (DualNumber Ω))) ≫ ξ) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (DualNumber Ω))) ≫ ξ' := by
    rw [Category.assoc, hξg]
  have hc : ∀ a : epsAt ξ ⟶ G, (a.left ≫ ψ) ≫ G'.hom = (epsAt ξ').hom := by
    intro a
    rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w a]
    simpa using hy
  let P : V → (epsAt ξ' ⟶ G') := fun e => Over.homMk ((M.pt e).left ≫ ψ) (hc (M.pt e))
  refine ⟨{ pt := P, tan := ?_, inj := ?_, onto := ?_, add := ?_, smul := ?_ }, fun e => rfl⟩
  · intro e
    exact mv_tan hψ hξg (v' := M.pt e) (v := P e) rfl (M.tan e)
  · intro e e' h
    apply M.inj
    have h1 : (M.pt e).left ≫ ψ = (M.pt e').left ≫ ψ := congrArg (fun a => Over.Hom.left a) h
    exact Over.OverMorphism.ext ((cancel_mono ψ).1 h1)
  · intro v hv
    have hφc : (v.left ≫ φ) ≫ G.hom = (epsAt ξ).hom := by
      rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w v]
      simp [hξ]
    let u : epsAt ξ ⟶ G := Over.homMk (v.left ≫ φ) hφc
    obtain ⟨e, he⟩ := M.onto u (mv_tan hφ hξ (v' := v) (v := u) rfl hv)
    refine ⟨e, Over.OverMorphism.ext ?_⟩
    show (M.pt e).left ≫ ψ = v.left
    rw [he]
    show (v.left ≫ φ) ≫ ψ = v.left
    rw [Category.assoc, φψ, Category.comp_id]
  · intro e e'
    apply Over.OverMorphism.ext
    show (M.pt (e + e')).left ≫ ψ = _
    rw [M.add]
    exact mv_mul hψ hy (a' := M.pt e) (b' := M.pt e') (a := P e) (b := P e') rfl rfl
  · intro c e
    show (M.pt (c • e)).left ≫ ψ = _ ≫ (M.pt e).left ≫ ψ
    rw [M.smul, Category.assoc]
end PositivityTheory.UnitarySelfGeneration.Isomove
