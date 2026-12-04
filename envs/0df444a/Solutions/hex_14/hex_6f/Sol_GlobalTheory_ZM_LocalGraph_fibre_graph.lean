-- Prove2me | solution 1 for GlobalTheory.ZM.LocalGraph.fibre_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:52:30.207641+00:00
-- url     : https://prove2.me/submissions/bc90559e-26f8-4f62-9747-eea2aea6f5c2

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFlaStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_a2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinatesStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwayProjectiveFormsThroughPoints
import Definitions.hex_13.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoFibreOfPullback
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomNearGoodPrimeOfGraphs
import Theorems.hex_77.hex_a5.Thm_GlobalTheory_ZM_LocalGraph_hom_ext_near
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_ZM_LocalGraph_map_mem_graphIdeal
import Theorems.hex_d1.hex_e8.Thm_GlobalTheory_AbLaw_Segre_isLB_box
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_0c.hex_e4.Thm_GlobalTheory_RepUniq_exists_iso_of_projRep
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_T_projRep_graph_segre_coordinates_fibre
import Theorems.hex_66.hex_b5.Thm_GlobalTheory_T_sectionCoordinateVector_exists_locally
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_ZM_RepBC_projRep_baseChange
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_ZM_SegreCoord_projRep_box
import Theorems.hex_61.hex_91.Thm_GlobalTheory_ZM_SegreCoord_secCoord_box
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_ba.hex_8c.Thm_GlobalTheory_ZM_SegreCoord_split_near
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.LocalGraph
open GlobalTheory.ZM.SegreCoord GlobalTheory.AbLaw.Segre
variable {R σ₁ σ₂ : Type} [CommRing R] [Finite σ₁] [Finite σ₂] {Z₁ Z₂ : Over (Sp R)}
  {I₁ : Ideal (MvPolynomial σ₁ R)} {I₂ : Ideal (MvPolynomial σ₂ R)} {M₁ : LB Z₁.left} {M₂ : LB Z₂.left}
  {th₁ : σ₁ → M₁.Sec} {th₂ : σ₂ → M₂.Sec}
namespace GlobalTheory.ZM.LocalGraph
theorem _root_.solution (h₁ : ProjRep I₁ Z₁.hom M₁ th₁) (h₂ : ProjRep I₂ Z₂.hom M₂ th₂)
    {P : Scheme.{0}} {p : P ⟶ Z₁.left} {q : P ⟶ Z₂.left} (sq : IsPullback p q Z₁.hom Z₂.hom)
    {S : Type} [CommRing S] (a : R →+* S) {J : Ideal (MvPolynomial (σ₁ × σ₂) S)} {Y : Scheme.{0}} {sY : Y ⟶ Sp S}
    {N : LB Y} {ty : σ₁ × σ₂ → N.Sec} (hY : ProjRep J sY N ty) (g : Y ⟶ P) (hg : g ≫ p ≫ Z₁.hom = sY ≫ spMap a)
    (hc : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (v : σ₁ × σ₂ → T), SecCoord N ty y v →
      SecCoord (box p q M₁ M₂) (fun i : σ₁ × σ₂ => boxSec p q (th₁ i.1) (th₂ i.2)) (y ≫ g) v)
    {K : Type} [CommRing K] (x : R →+* K) (x' : S →+* K) (hx : x'.comp a = x) {W : Scheme.{0}} (s : W ⟶ Sp K)
    (a₁ : W ⟶ Z₁.left) (a₂ : W ⟶ Z₂.left) (pb : IsPullback a₁ s Z₁.hom (spMap x)) (e₂ : a₂ ≫ Z₂.hom = s ≫ spMap x)
    (hJ : ∀ (T : Type) [CommRing T] (β : K →+* T) (v : σ₁ × σ₂ → T), Ideal.span (Set.range v) = ⊤ →
      ((∀ F ∈ graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂, MvPolynomial.eval₂ β v F = 0) ↔
        ∀ F ∈ J.map (MvPolynomial.map x'), MvPolynomial.eval₂ β v F = 0)) :
    ∃ e : W ⟶ Y, IsPullback e s sY (spMap x') ∧ e ≫ g ≫ p = a₁ ∧ e ≫ g ≫ q = a₂ := by
  obtain ⟨N', ty', hW, hcW⟩ := GlobalTheory.T.projRep_graph_segre_coordinates_fibre R K σ₁ σ₂ x I₁ I₂ Z₁ Z₂ M₁ M₂ th₁ th₂ W s a₁ a₂ h₁ h₂ pb e₂
  have hpb := IsPullback.of_hasPullback sY (spMap x')
  obtain ⟨t₁, hrep₁, hc₁⟩ := GlobalTheory.ZM.RepBC.projRep_baseChange S K _ x' J Y _ sY _ _ N ty hY hpb
  obtain ⟨e, he, -, hce⟩ := GlobalTheory.RepUniq.exists_iso_of_projRep K _ _ _ W _ s _ N' _ ty' t₁ hW hrep₁ hJ
  have h0 : IsPullback e.hom s (pullback.snd sY (spMap x')) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have h1 : IsPullback (e.hom ≫ pullback.fst sY (spMap x')) s sY (spMap x') := by simpa using h0.paste_horiz hpb
  have hP := projRep_box p q th₁ th₂ sq h₁ h₂
  have key : (e.hom ≫ pullback.fst sY (spMap x')) ≫ g = sq.lift a₁ a₂ (pb.w.trans e₂.symm) := by
    refine hom_ext_near _ _ fun w => ?_
    have hB := isLB_box a₁ a₂ h₁.1 h₂.1
    obtain ⟨T₀, _, y₀, v₀, hy₀, ⟨z, hz⟩, hv₀⟩ := (GlobalTheory.T.sectionCoordinateVector_exists_locally W _ _
      (fun i : σ₁ × σ₂ => boxSec a₁ a₂ (th₁ i.1) (th₂ i.2)) hB).2.2 w
    obtain ⟨T, _, φ, hφ, ⟨z', hz'⟩, u, v, hu, hv, -⟩ := split_near a₁ a₂ th₁ th₂ h₁.1 h₂.1 y₀ v₀ hv₀ z
    refine ⟨_, spMap φ ≫ y₀, inferInstance, ⟨z', by rw [Scheme.Hom.comp_apply, hz', hz]⟩, ?_⟩
    rw [← Category.assoc] at hu hv
    generalize spMap φ ≫ y₀ = y at hu hv
    obtain ⟨β, hβ⟩ : ∃ β : K →+* T, y ≫ s = spMap β := ⟨(Spec.preimage (y ≫ s)).hom, (Spec.map_preimage _).symm⟩
    have c := hcW T y u v hu hv
    refine (hP.2.2 T (β.comp x) (fun i => u i.1 * v i.2) (hW.2.1 T β y _ hβ c).1 ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · intro F hF
      have := (hW.2.1 T β y _ hβ c).2 _ (map_mem_graphIdeal sq x s a₁ a₂ pb.w e₂ hF)
      rwa [MvPolynomial.eval₂_map] at this
    · rw [Category.assoc, Category.assoc, hg, ← Category.assoc _ sY, h1.w, Category.assoc, ← Category.assoc y, hβ,
        spc, spc, hx]
    · have := hc T _ _ ((hc₁ T _ _).1 ((hce T y _).1 c))
      simpa only [Category.assoc] using this
    · rw [Category.assoc, sq.lift_fst_assoc, pb.w, ← Category.assoc, hβ, spc]
    · exact secCoord_box p q th₁ th₂ _ u v (by rwa [Category.assoc, sq.lift_fst]) (by rwa [Category.assoc, sq.lift_snd])
  refine ⟨_, h1, ?_, ?_⟩
  · rw [← Category.assoc, key, sq.lift_fst]
  · rw [← Category.assoc, key, sq.lift_snd]
end GlobalTheory.ZM.LocalGraph
