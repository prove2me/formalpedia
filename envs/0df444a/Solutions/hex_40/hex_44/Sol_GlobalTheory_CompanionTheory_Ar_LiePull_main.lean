-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LiePull.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:05:23.577138+00:00
-- url     : https://prove2.me/submissions/0d5a1a8e-79a8-4596-888e-faf9cb7eeb99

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
import Theorems.hex_36.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_bc
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_ext_up
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_core
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_semilin
import Theorems.hex_3a.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_indep_of_bases
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_genMap_stalkMap
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_map_genPt
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_carrier
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_T_lie_model_free_over_local_ring
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.CompanionTheory.Ar.LiePull
theorem _root_.solution : ∀ (X X' : Scheme.{0}) (Ω Ω' : Type) [Field Ω] [Field Ω'] (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω' ⟶ X') (f : X' ⟶ X)
    (i : Ω →+* Ω') (G : Over X) (G' : Over X') [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
    (φ : G'.left ⟶ G.left) (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
    (M : LieModel G ξ V) (M' : LieModel G' ξ' V') (j : V →+ V'), IsCptGen ξ → IsCptGen ξ' →
    GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i → IsGrpPullback G' G f φ → Smooth G.hom →
    (∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left) →
    IsExtOver i j ∧ Submodule.span Ω' (Set.range j) = ⊤ ∧ M'.lat = M.lat.pull ξ' f j := by
  intro X X' Ω Ω' _ _ ξ ξ' f i G G' _ _ _ _ φ V V' _ _ _ _ M M' j hξ hξ' hd hG hs hj
  have hbc : ∀ (m : ℕ) (B : Module.Basis (Fin m) Ω V), LinearIndependent Ω' (fun k => j (B k)) ∧
      Submodule.span Ω' (Set.range fun k => j (B k)) = ⊤ := fun m B =>
    bc hs i ξ (ξ' ≫ f) (Eq.symm hd) M (LieMove.pushModel hG M') B (fun k => j (B k)) (fun k => hj _)
  obtain ⟨m, ⟨b₁⟩⟩ := GlobalTheory.T.lie_model_free_over_local_ring X G hs Ω ξ V M
  refine ⟨⟨semilin hG hj, fun n b hb => indep_of_bases b₁ j (fun m B => (hbc m B).1) b hb⟩, ?_, ?_⟩
  · refine top_le_iff.1 ((hbc m b₁).2.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · funext p'
    have hp : genPt ξ ⤳ f p'.1 := RegAtDom.map_genPt hd ▸ p'.2.map f.continuous
    have hx := LieCarrier.genMap_fromSpecStalk (ξ := ξ) ⟨f p'.1, hp⟩
    have hx' := LieCarrier.genMap_fromSpecStalk (ξ := ξ') p'
    have hρ : Spec.map (CommRingCat.ofHom (f.stalkMap p'.1).hom) ≫ X.fromSpecStalk (f p'.1) =
        X'.fromSpecStalk p'.1 ≫ f := Scheme.SpecMap_stalkMap_fromSpecStalk f
    have hρ' : (genMap ξ' p').comp (f.stalkMap p'.1).hom = i.comp (genMap ξ ⟨f p'.1, hp⟩) :=
      RingHom.ext (RegAtDom.genMap_stalkMap hd p'.1 p'.2 hp)
    have car := fun e => (lieLat_carrier X G Ω ξ V M ⟨f p'.1, hp⟩).1 e
    have car' := fun e => (lieLat_carrier X' G' Ω' ξ' V' M' p').1 e
    apply le_antisymm
    · intro e' he'
      obtain ⟨v', hv'⟩ := (car' e').1 he'
      obtain ⟨n, b, c, hb, rfl⟩ := core (A := X.presheaf.stalk (f p'.1)) (A' := X'.presheaf.stalk p'.1)
        (g := genMap ξ ⟨f p'.1, hp⟩) (g' := genMap ξ' p') (ρ := (f.stalkMap p'.1).hom) (x := X.fromSpecStalk (f p'.1))
        (x' := X'.fromSpecStalk p'.1) (M := M) (M' := M') (j := j) hs hG hj (hξ.inj _) (hξ'.inj p') hρ hρ' hx hx' hv'
      refine Submodule.sum_mem _ fun k _ => ?_
      have h₁ : j (b k) ∈ M.lat.pull ξ' f j p' :=
        Submodule.subset_span ⟨hp, b k, (car _).2 (hb k), rfl⟩
      exact Submodule.smul_mem _ (⟨genMap ξ' p' (c k), c k, rfl⟩ : regAt ξ' p') h₁
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨h, e, he, rfl⟩
      obtain ⟨v, hv⟩ := (car e).1 he
      obtain ⟨v', hv', -⟩ := ext_up (A := X.presheaf.stalk (f p'.1)) (A' := X'.presheaf.stalk p'.1)
        (g := genMap ξ ⟨f p'.1, hp⟩) (g' := genMap ξ' p') (ρ := (f.stalkMap p'.1).hom) (x := X.fromSpecStalk (f p'.1))
        (x' := X'.fromSpecStalk p'.1) (M := M) (M' := M') (j := j) hG hj hρ hρ' hx' hv
      exact (car' _).2 ⟨v', hv'⟩
end GlobalTheory.CompanionTheory.Ar.LiePull
