-- Prove2me | solution 1 for GlobalTheory.ThetaClosed.exists_ideal_hasTh_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:48.115106+00:00
-- url     : https://prove2.me/submissions/67058bc2-946d-4572-9ee6-283398e04c78

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBaseStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Theorems.hex_53.hex_60.Thm_GlobalTheory_ThetaClosed_exists_ideal_of_locally
import Theorems.hex_e6.hex_ab.Thm_GlobalTheory_ThetaClosed_exists_unit_of_minors
import Theorems.hex_7b.hex_9f.Thm_GlobalTheory_ThetaClosed_span_map_eq_top
import Theorems.hex_0d.hex_6d.Thm_GlobalTheory_ThetaClosed_hasTh_unit_mul
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_ThetaClosed_hasTh_of_local
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_32.hex_01.Thm_GlobalTheory_T_exists_thetaConstants_locally_on_base
import Theorems.hex_da.hex_87.Thm_GlobalTheory_T_hasThetaConstants_ring_baseChange
import Theorems.hex_d4.hex_cc.Thm_GlobalTheory_T_thetaConstants_unique_up_to_unit
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_T_thetaCosetNonvanishing_of_hasTh
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
  (t : TObj g (N' ^ 2) J b s)
namespace GlobalTheory.ThetaClosed
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (o : Type) [CommRing o] (g N' : ℕ) (J : Type) (b : TBase o (N' ^ 2)) (R : Type) [CommRing R] (s : Sp R ⟶ Sp o) (t : TObj g (N' ^ 2) J b s) (v : Ix g (N' ^ 2) → R), Odd N' → 3 ≤ N' → Ideal.span (Set.range v) = ⊤ → ∃ 𝔞 : Ideal R, ∀ (R' : Type) [CommRing R'] (y : R →+* R'), t.HasTh (spMap y) (fun a => y (v a)) ↔ ∀ r ∈ 𝔞, y r = 0 := by
  intro h₁ h₂ o _ g N' J b R _ s t v ho h3 hv
  have bc : ∀ (R' R'' : Type) [CommRing R'] [CommRing R''] (y : R →+* R') (φ : R' →+* R'') (w : Ix g (N' ^ 2) → R'),
      t.HasTh (spMap y) w → t.HasTh (spMap (φ.comp y)) (fun a => φ (w a)) := fun R' R'' _ _ y φ w H =>
    spMap_comp' y φ ▸ T.hasThetaConstants_ring_baseChange h₂ o g N' J b _ s t R' R'' φ _ w H
  refine exists_ideal_of_locally (fun R' _ y => t.HasTh (spMap y) (fun a => y (v a)))
    (fun R' R'' _ _ y φ H => bc R' R'' y φ _ H) (fun R' _ y H => hasTh_of_local t ho fun q hq => ?_) fun p => ?_
  · obtain ⟨f, hf, H⟩ := H q hq
    exact ⟨f, hf, by rw [spMap_comp']; exact H⟩
  obtain ⟨R₁, _, x, w₁, hx, hp, H₁⟩ := T.exists_thetaConstants_locally_on_base h₁ h₂ o g N' J b _ s t ho p
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  obtain ⟨_, ⟨f, rfl⟩, hf, hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp
    (Spec.map φ).isOpenEmbedding.isOpen_range
  let L := Localization.Away f
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (Spec.map φ) (spMap (algebraMap R L))
    ((PrimeSpectrum.localization_away_comap_range L f).le.trans hle))
  have e : ψ.hom.comp φ.hom = algebraMap R L := by
    have := IsOpenImmersion.lift_fac (Spec.map φ) (spMap (algebraMap R L))
      ((PrimeSpectrum.localization_away_comap_range L f).le.trans hle)
    rw [← hψ, ← Spec.map_comp] at this
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  obtain ⟨w, H⟩ : ∃ w, t.HasTh (spMap (algebraMap R L)) w := ⟨_, e ▸ bc R₁ L φ.hom ψ.hom w₁ H₁⟩
  have hw : Ideal.span (Set.range w) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨c, hc⟩ := T.thetaCosetNonvanishing_of_hasTh h₁ h₂ o g N' J b _ s t N' L _ w m (by omega) dvd_rfl H hm.isPrime 0
    exact hc (hle (Ideal.subset_span ⟨_, rfl⟩))
  let M : Ideal L := Ideal.span {m | ∃ a c, m = algebraMap R L (v a) * w c - algebraMap R L (v c) * w a}
  refine ⟨f, hf, M.comap (algebraMap R L), fun R' _ y hy => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z : L →+* R', y = z.comp (algebraMap R L) :=
    ⟨IsLocalization.Away.lift f hy, (IsLocalization.Away.lift_comp f hy).symm⟩
  have H' := bc L R' _ z w H
  refine ⟨fun Hy r hr => ?_, fun Hy => ?_⟩
  · obtain ⟨u, hu⟩ := T.thetaConstants_unique_up_to_unit h₁ h₂ o g N' J b _ s t R' _ _ _ Hy H' (span_map_eq_top _ hv)
    have : M ≤ RingHom.ker z := Ideal.span_le.2 (by
      rintro _ ⟨a, c, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, hu, hu]
      simp only [RingHom.comp_apply]
      ring)
    exact this hr
  · have hM : M ≤ RingHom.ker z := by
      rw [← IsLocalization.map_comap (Submonoid.powers f) L M, Ideal.map_le_iff_le_comap]
      exact fun r hr => Hy r hr
    obtain ⟨u, hu⟩ := exists_unit_of_minors (span_map_eq_top (z.comp (algebraMap R L)) hv) (span_map_eq_top z hw)
      fun a c => by
        have := hM (Ideal.subset_span ⟨a, c, rfl⟩)
        rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at this
        exact this
    rw [funext hu]
    exact hasTh_unit_mul t u H'
end GlobalTheory.ThetaClosed
