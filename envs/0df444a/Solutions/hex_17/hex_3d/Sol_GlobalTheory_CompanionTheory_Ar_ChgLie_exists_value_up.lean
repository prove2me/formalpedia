-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChgLie.exists_value_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:36.344131+00:00
-- url     : https://prove2.me/submissions/ba3478cc-6614-4440-a1b4-14a5f932823a

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_de.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductMapIffStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_da.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentFirst
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_dualMap_comp
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_ext_up
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_genMap_stalkMap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_a1.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_spMap_comp__848623ba2e37
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChgLie
variable {X X₀ : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.ChgLie
theorem _root_.solution {t : SAB H X₀} {t' : SAB H X} {f : X ⟶ X₀} (m : SABMap t' t f)
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ X₀} {i : Ω₀ →+* Ω}
    (hall : ∀ q : X, genPt ξ ⤳ q) (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ ξ₀ f i) {V V' : Type} [AddCommGroup V] [Module Ω₀ V]
    [AddCommGroup V'] [Module Ω V'] {M : LieModel t.G ξ₀ V} {M' : LieModel t'.G ξ V'} {j : V →+ V'}
    (hj : ∀ e, (M'.pt (j e)).left ≫ m.φ = spMap (dualMap i) ≫ (M.pt e).left)
    (z : Spec (CommRingCat.of ℂ) ⟶ X) {e : V} {v₀ : epsAt (z ≫ f) ⟶ t.G} (hv : M.ValAt (z ≫ f) e v₀) :
    ∃ v : epsAt z ⟶ t'.G, M'.ValAt z (j e) v ∧ v₀.left = v.left ≫ m.φ := by
  obtain ⟨h₀, w, hw, hwz⟩ := hv
  have hp : genPt ξ₀ ⤳ f (centre z) := h₀
  have hρ : Spec.map (CommRingCat.ofHom (f.stalkMap (centre z)).hom) ≫ X₀.fromSpecStalk (f (centre z)) =
      X.fromSpecStalk (centre z) ≫ f := Scheme.SpecMap_stalkMap_fromSpecStalk f
  have hρ' : (genMap ξ ⟨centre z, hall _⟩).comp (f.stalkMap (centre z)).hom = i.comp (genMap ξ₀ ⟨f (centre z), hp⟩) :=
    RingHom.ext (RegAtDom.genMap_stalkMap hd _ (hall _) hp)
  have hx' := LieCarrier.genMap_fromSpecStalk (ξ := ξ) ⟨centre z, hall _⟩
  obtain ⟨u, hu, huφ⟩ := LiePull.ext_up (A := X₀.presheaf.stalk (f (centre z))) (A' := X.presheaf.stalk (centre z))
    (g := genMap ξ₀ ⟨f (centre z), hp⟩) (g' := genMap ξ ⟨centre z, hall _⟩) (ρ := (f.stalkMap (centre z)).hom)
    (x := X₀.fromSpecStalk (f (centre z))) (x' := X.fromSpecStalk (centre z)) (M := M) (M' := M') (j := j) m.cart hj hρ
    hρ' hx' hw
  have hc : Spec.map (CommRingCat.ofHom (Scheme.stalkClosedPointTo z).hom) ≫ X.fromSpecStalk (centre z) = z :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  refine ⟨LieCarrier.epsHom _ _ z hc ≫ u, ⟨hall _, u, hu, rfl⟩, ?_⟩
  have e1 : (LieCarrier.epsHom _ _ z hc ≫ u).left =
      Spec.map (CommRingCat.ofHom (dualMap (Scheme.stalkClosedPointTo z).hom)) ≫ u.left := rfl
  have e2 : (Scheme.stalkClosedPointTo (z ≫ f)).hom =
      (Scheme.stalkClosedPointTo z).hom.comp (f.stalkMap (centre z)).hom := by
    rw [Scheme.stalkClosedPointTo_comp]
    rfl
  have e4 : spMap (dualMap (Scheme.stalkClosedPointTo (z ≫ f)).hom) =
      spMap (dualMap (Scheme.stalkClosedPointTo z).hom) ≫ spMap (dualMap (f.stalkMap (centre z)).hom) := by
    rw [e2]
    exact (congrArg spMap (LiePull.dualMap_comp (f.stalkMap (centre z)).hom (Scheme.stalkClosedPointTo z).hom).symm).trans
      (spMap_comp' _ _)
  have e3 : (LieCarrier.epsHom _ _ z hc ≫ u).left ≫ m.φ = spMap (dualMap (Scheme.stalkClosedPointTo z).hom) ≫
      spMap (dualMap (f.stalkMap (centre z)).hom) ≫ w.left :=
    (congrArg (· ≫ m.φ) e1).trans ((Category.assoc _ _ _).trans
      (congrArg (spMap (dualMap (Scheme.stalkClosedPointTo z).hom) ≫ ·) huφ))
  exact hwz.trans (((congrArg (· ≫ w.left) e4).trans (Category.assoc _ _ _)).trans e3.symm)
end GlobalTheory.CompanionTheory.Ar.ChgLie
