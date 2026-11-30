-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceFamilyOverlap.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:57.35059+00:00
-- url     : https://prove2.me/submissions/2a9ac1ea-40e1-42e8-a27a-19306d982ce1

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_ad.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIso
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Definitions.hex_02.hex_1b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyOverlap
import Theorems.hex_43.hex_00.Thm_PositivityTheory_Xgn_SequenceFamilyOverlap_dualMap_comp
import Theorems.hex_27.hex_0b.Thm_PositivityTheory_Xgn_SequenceFamilyOverlap_lieBC
import Theorems.hex_a9.hex_2a.Thm_PositivityTheory_Xgn_SequenceFamilyOverlap_pts_bc
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_BT_HTBaseChange_dualMap_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_T_hodge_tate_functional_base_change
import Theorems.hex_2d.hex_d7.Thm_GlobalTheory_T_quasi_finite_group_finite
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_T_torsion_along_base_change
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_d9.hex_8f.Thm_PositivityTheory_UnitarySelfGeneration_bt_exists_bc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceFamilyOverlap
namespace PositivityTheory.Xgn.SequenceFamilyOverlap
theorem _root_.solution {R B Ω : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field Ω] (φ : R →+* B)
    (hφ : Function.Injective φ) (k : R →+* Ω) (k' : B →+* Ω) (hk : ∀ r, k' (φ r) = k r)
    (a : FractionRing R →+* Ω) (a' : FractionRing B →+* Ω) (ha : ∀ r, a (algebraMap R _ r) = k r)
    (ha' : ∀ r, a' (algebraMap B _ r) = k' r)
    {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom) (x : Sp R ⟶ X) (x' : Sp B ⟶ X)
    (hx : x' = spMap φ ≫ x) {ξ : Sp Ω ⟶ X} {T : Type} [CommGroup T] (Γ : QFGroup R T) (N : ℕ)
    (i : Γ.G.left ⟶ G.left) (hi : Γ.IsTorsionAlong G x N i)
    {L L' Li : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module B L'] [AddCommGroup Li] [Module Ω Li]
    (M : LieModel G x L) (M' : LieModel G x' L') (M₀ : LieModel G ξ Li) (tl : L → Li)
    (htl : ∀ v, (M₀.pt (tl v)).left = spMap (dualMap k) ≫ (M.pt v).left) (jj : L' →+ Li)
    (hjj : ∀ v, (M₀.pt (jj v)).left = spMap (dualMap k') ≫ (M'.pt v).left)
    (hjs : ∀ (b : B) e, jj (b • e) = k' b • jj e) :
    (∀ l, tl l ∈ Set.range jj) ∧
    ∃ (Γ' : QFGroup B T) (i' : Γ'.G.left ⟶ G.left), Γ'.IsTorsionAlong G x' N i' ∧
      (∀ t, spMap a ≫ (Γ.pt t).left ≫ i = spMap a' ≫ (Γ'.pt t).left ≫ i') ∧
      ∀ (χ : T →* Rˣ) (w : Module.Dual R L) (W : Module.Dual Ω Li), (∀ l, W (tl l) = k (w l)) →
        Γ.IsHT i M N χ w → ∃ w' : Module.Dual B L', (∀ e, W (jj e) = k' (w' e)) ∧
          Γ'.IsHT i' M' N ((Units.map (φ : R →* B)).comp χ) w' := by
  subst hx
  haveI := GlobalTheory.T.quasi_finite_group_finite R T Γ
  letI : Algebra R B := φ.toAlgebra
  obtain ⟨Γ', F, hF⟩ := PositivityTheory.UnitarySelfGeneration.bt_exists_bc R T Γ B φ hφ
  have tor := GlobalTheory.T.torsion_along_base_change R T Γ X G x N i hi B φ Γ' F hF
  obtain ⟨β, hβ, -, hsp, hext⟩ := lieBC φ x _ rfl hsm M M'
  have hc : ∀ l, jj (β l) = tl l := fun l => M₀.inj (Over.OverMorphism.ext (by
    have e : k'.comp φ = k := RingHom.ext hk
    rw [hjj, htl, hβ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, dualMap_comp, e]))
  refine ⟨fun l => ⟨_, hc l⟩, Γ', F ≫ i, tor, fun t => ?_, fun χ w W hW H => ?_⟩
  · have := pts_bc hF a a' (fun r => by rw [ha, ha', hk]) t
    rw [← Category.assoc, this]
    simp only [Category.assoc]
  · obtain ⟨w', hw'⟩ := hext w
    refine ⟨w', fun e => ?_, GlobalTheory.T.hodge_tate_functional_base_change R T Γ X G x N i hi L M B Γ' F hF tor L' M' β hβ hsp χ w w' hw' H⟩
    have he : e ∈ Submodule.span B (Set.range β) := by rw [hsp]; trivial
    induction he using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      rw [hc, hW, hw', hk]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hjs, hb]
end PositivityTheory.Xgn.SequenceFamilyOverlap
