-- Prove2me | solution 1 for GlobalTheory.SS.FrobTorsion.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:34:27.530003+00:00
-- url     : https://prove2.me/submissions/fb73e5ed-e18b-4f46-83a6-bc522674bb12

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfSurjective
import Definitions.hex_33.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusAbelianQuotientPDivisibleSmoothGroupStatement
import Definitions.hex_96.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobGPowAndClosedSubgroup
import Definitions.hex_3c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobGSplitTorusPow
import Definitions.hex_de.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPowOfFix
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_81.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionPullbackPowerLocusLeStatement
import Definitions.hex_99.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsImage
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionAbelianVarietyLeConstMulPowStatement
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolyNormSqRootsStatement
import Definitions.hex_92.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrobeniusOnTorsion
import Theorems.hex_2c.hex_5b.Thm_GlobalTheory_SS_FrobTorsion_card_torsion_le_mul
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_SS_FrobTorsion_polyPt_comp
import Theorems.hex_0f.hex_f9.Thm_GlobalTheory_SS_FrobTorsion_pullPow_pull
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_SS_FrobTorsion_isMonHom_id_pow
import Theorems.hex_7c.hex_16.Thm_GlobalTheory_SS_FrobTorsion_norm_lt_of_normSq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_61.hex_66.Thm_GlobalTheory_AbelianImage_exists_image
import Theorems.hex_73.hex_58.Thm_GlobalTheory_AbelianImage_isCommMonObj_of_mono
import Theorems.hex_d8.hex_82.Thm_GlobalTheory_AbelianImage_isMonHom_of_comp_mono
import Theorems.hex_3a.hex_a1.Thm_GlobalTheory_AbelianSubgroupFinite_isCommMonObj_of_mono
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_FlatQuotient_epi_of_flat_surjective
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_83.hex_ad.Thm_GlobalTheory_SS_AmpSub_ampleCub_pull_and_pullPow
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_11.hex_b7.Thm_GlobalTheory_SS_DivSemi_isMonHom_id_pow
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_cb.hex_75.Thm_GlobalTheory_T_card_torsion_abelianVariety_le_const_mul_pow
import Theorems.hex_da.hex_16.Thm_GlobalTheory_T_card_torsion_pullbackPowerLocus_le
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_UU_TQ_exists_desc
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_3f.hex_75.Thm_P2M_GlobalTheory_T_exists_poly_normSq_roots__42597430cd16
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
namespace GlobalTheory.SS.FrobTorsion
variable {S : Scheme.{0}}
private theorem isMonHom_mul_degeneration {S : Scheme.{0}} {M G : Over S} [MonObj M] [GrpObj G] [IsCommMonObj G]
    (f g : M ⟶ G) [IsMonHom f] [IsMonHom g] : IsMonHom (f * g) := by
  rw [Hom.mul_def]
  infer_instance
private theorem comp_mul_inv_pow_eq_one_iff {S : Scheme.{0}} {N Z : Over S} [GrpObj N] [IsCommMonObj N] (E : N ⟶ N) (Q : ℕ)
    (x : Z ⟶ N) : x ≫ (E * ((𝟙 N) ^ Q)⁻¹) = 1 ↔ x ≫ E = x ^ Q := by
  rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_pow, Category.comp_id, mul_inv_eq_one]
private theorem inv_mul_mul_mul_eq_mul {S : Scheme.{0}} {N : Over S} [GrpObj N] [IsCommMonObj N] (E : N ⟶ N) [IsMonHom E] (Q : ℕ) :
    E ≫ (E * ((𝟙 N) ^ Q)⁻¹) = (E * ((𝟙 N) ^ Q)⁻¹) ≫ E := by
  rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_pow, Category.comp_id, MonObj.mul_comp, GrpObj.inv_comp,
    MonObj.pow_comp, Category.id_comp]
end GlobalTheory.SS.FrobTorsion
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.FrobTorsion
variable {S : Scheme.{0}}
namespace GlobalTheory.SS.FrobTorsion
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (N : Over (Sp k)) [GrpObj N] (hN : SmConn N)
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : Over (Sp k)) [GrpObj B]
    (i : splitTorus (Sp k) X ⟶ N) (q : N ⟶ B) (hq : IsQuot i q) (hB : IsAbelianScheme B)
    (L : LB N.left) (hL : AmpleCub N L) (E : N ⟶ N) [IsMonHom E] (Q : ℕ) (hQ : 2 ≤ Q)
    (hE : PullPow E.left L Q) (hi : i ≫ E = i ^ Q) (a : ℕ) (ha : SmoothOfRelativeDimension a B.hom) :
    ∃ (a' C : ℕ) (P : Polynomial ℤ), a' ≤ a ∧ (∀ β : ℂ, Polynomial.aeval β P = 0 → ‖β‖ < Q) ∧
      (∀ n : ℕ, (n : k) ≠ 0 → (Finite {x : 𝟙_ (Over (Sp k)) ⟶ N // x ^ n = 1} ∧
        Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ N // x ^ n = 1} ≤ C * n ^ (Module.finrank ℤ X + 2 * a')) ∧
        Finite {x : 𝟙_ (Over (Sp k)) ⟶ N // x ≫ E = x ^ Q ∧ x ^ n = 1} ∧
        Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ N // x ≫ E = x ^ Q ∧ x ^ n = 1} ≤ C * n ^ Module.finrank ℤ X) ∧
      ∀ y : 𝟙_ (Over (Sp k)) ⟶ N, polyPt (show End N from E) P y ≫ E = polyPt (show End N from E) P y ^ Q := by
  have : IsCommMonObj N := hN.1
  obtain ⟨hi_hom, hq_hom, hq_flat, hq_surj, hq_aff, hq_pb, _⟩ := id hq
  have := hi_hom
  have := hq_hom
  have := hq_flat
  have := hq_surj
  have := hq_aff
  have : IsMonHom ((𝟙 N) ^ Q) := isMonHom_id_pow N Q
  have hRhom : IsMonHom (E * ((𝟙 N) ^ Q)⁻¹) := isMonHom_mul_degeneration _ _
  have hiq : i ≫ q = 1 := hq_pb.w
  have hiR : i ≫ (E * ((𝟙 N) ^ Q)⁻¹) = toUnit _ ≫ η[N] := by
    rw [(comp_mul_inv_pow_eq_one_iff E Q i).2 hi]
    rfl
  obtain ⟨ψ, hψ, hqψ⟩ := GlobalTheory.FlatQuotient.exists_desc q i (E * ((𝟙 N) ^ Q)⁻¹) hq_pb hiR
  have := hψ
  have hiEq : i ≫ (E ≫ q) = toUnit _ ≫ η[B] := by
    rw [← Category.assoc, hi, MonObj.pow_comp, hiq, one_pow]
    rfl
  obtain ⟨EB, _, hqEB⟩ := GlobalTheory.FlatQuotient.exists_desc q i (E ≫ q) hq_pb hiEq
  have hepi : Epi q := GlobalTheory.FlatQuotient.epi_of_flat_surjective q
  have hψE : EB ≫ ψ = ψ ≫ E := by
    apply hepi.left_cancellation
    rw [← Category.assoc, hqEB, Category.assoc, hqψ, inv_mul_mul_mul_eq_mul, ← Category.assoc, hqψ]
  obtain ⟨B', _, ν, π, hB', hν, hνci, hπν, hstab, hdim⟩ :=
    GlobalTheory.AbelianImage.exists_image k N hN B hB ψ hψ
  have := hν
  have := hνci
  obtain ⟨F', hF', hF'ν⟩ := hstab E inferInstance (fun x => ⟨x ≫ EB, by
    simp only [Category.assoc, hψE]⟩)
  have := hF'
  obtain ⟨a', ha'le, ha'⟩ := hdim a ha
  have hL' : AmpleCub B' (L.pull ν.left) :=
    (GlobalTheory.SS.AmpSub.ampleCub_pull_and_pullPow (Sp k) N L hL).1 B' ν hν hνci
  have hpp : PullPow F'.left (L.pull ν.left) Q :=
    pullPow_pull ν.left (by rw [← Over.comp_left, hF'ν, Over.comp_left]) hE
  obtain ⟨P, _, hProots, hPkill⟩ := GlobalTheory.T.exists_poly_normSq_roots' k B' hB' (L.pull ν.left) hL' F' Q hF' hpp
  obtain ⟨C2, hC2⟩ := GlobalTheory.T.card_torsion_pullbackPowerLocus_le k N hN X B i q hq hB L hL E Q hQ inferInstance hE hi
  obtain ⟨C3, hC3⟩ := GlobalTheory.T.card_torsion_abelianVariety_le_const_mul_pow k B' hB' (L.pull ν.left) hL' a' ha'
  have hmono : Mono ν := by
    have : Mono ν.left := inferInstance
    exact (Over.forget _).mono_of_mono_map this
  have : IsMonHom π := by
    have : IsMonHom (π ≫ ν) := by rw [hπν]; infer_instance
    exact GlobalTheory.AbelianImage.isMonHom_of_comp_mono π ν
  have : IsCommMonObj B' := GlobalTheory.AbelianImage.isCommMonObj_of_mono ν
  have hker : ∀ x : 𝟙_ (Over (Sp k)) ⟶ N, x ≫ q ≫ π = 1 → x ≫ E = x ^ Q := by
    intro x hx
    rw [← comp_mul_inv_pow_eq_one_iff, ← hqψ, ← hπν, ← Category.assoc q, ← Category.assoc, hx, MonObj.one_comp]
  refine ⟨a', C2 * (C3 + 1), P, ha'le, fun β hβ => norm_lt_of_normSq hQ (hProots β hβ), ?_, ?_⟩
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact absurd (by rw [h, Nat.cast_zero]) hn
      · exact h
    obtain ⟨hfin2, hcard2⟩ := hC2 n hn1
    obtain ⟨hfin3, hcard3⟩ := hC3 n hn
    letI : CommGroup (𝟙_ (Over (Sp k)) ⟶ N) := Hom.commGroup
    letI : CommGroup (𝟙_ (Over (Sp k)) ⟶ B') := Hom.commGroup
    let f : (𝟙_ (Over (Sp k)) ⟶ N) →* (𝟙_ (Over (Sp k)) ⟶ B') :=
      { toFun := fun x => x ≫ q ≫ π
        map_one' := MonObj.one_comp _
        map_mul' := fun x y => MonObj.mul_comp x y _ }
    let emb : {x : 𝟙_ (Over (Sp k)) ⟶ N // f x = 1 ∧ x ^ n = 1} →
        {x : 𝟙_ (Over (Sp k)) ⟶ N // x ≫ E = x ^ Q ∧ x ^ n = 1} := fun x => ⟨x.1, hker x.1 x.2.1, x.2.2⟩
    have hemb : Function.Injective emb := by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    have : Finite {x : 𝟙_ (Over (Sp k)) ⟶ N // f x = 1 ∧ x ^ n = 1} := Finite.of_injective emb hemb
    obtain ⟨hfin, hcard⟩ := card_torsion_le_mul f n
    have hk := Nat.card_le_card_of_injective emb hemb
    refine ⟨⟨hfin, ?_⟩, hfin2, ?_⟩
    · calc Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ N // x ^ n = 1}
          ≤ Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ N // f x = 1 ∧ x ^ n = 1} *
              Nat.card {y : 𝟙_ (Over (Sp k)) ⟶ B' // y ^ n = 1} := hcard
        _ ≤ (C2 * n ^ Module.finrank ℤ X) * (C3 * n ^ (2 * a')) := Nat.mul_le_mul (hk.trans hcard2) hcard3
        _ ≤ C2 * (C3 + 1) * n ^ (Module.finrank ℤ X + 2 * a') := by
          rw [pow_add]
          have : C3 ≤ C3 + 1 := Nat.le_succ C3
          calc C2 * n ^ Module.finrank ℤ X * (C3 * n ^ (2 * a'))
              = C2 * C3 * (n ^ Module.finrank ℤ X * n ^ (2 * a')) := by ring
            _ ≤ C2 * (C3 + 1) * (n ^ Module.finrank ℤ X * n ^ (2 * a')) := by gcongr
    · calc Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ N // x ≫ E = x ^ Q ∧ x ^ n = 1}
          ≤ C2 * n ^ Module.finrank ℤ X := hcard2
        _ ≤ C2 * (C3 + 1) * n ^ Module.finrank ℤ X := by
          gcongr
          exact Nat.le_mul_of_pos_right C2 (Nat.succ_pos C3)
  · intro y
    rw [← comp_mul_inv_pow_eq_one_iff, polyPt_comp (E * ((𝟙 N) ^ Q)⁻¹) E E (inv_mul_mul_mul_eq_mul E Q) P y, ← hqψ, ← hπν,
      show y ≫ q ≫ π ≫ ν = ((y ≫ q) ≫ π) ≫ ν by simp only [Category.assoc],
      ← polyPt_comp ν F' E hF'ν P, hPkill, MonObj.one_comp]
end GlobalTheory.SS.FrobTorsion
