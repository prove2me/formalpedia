-- Prove2me | solution 1 for GlobalTheory.exists_bundleIso_extending_generic_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:16.053045+00:00
-- url     : https://prove2.me/submissions/64ddfacb-2523-48ef-9715-71624684a401

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleIsoExtendingGenericCompleteLocalNorm
import Theorems.hex_e2.hex_1e.Thm_GlobalTheory_GenExtendCompat_exists_gen_of_compat
import Theorems.hex_40.hex_a4.Thm_GlobalTheory_GenericIso_exists_unit_of_genericRel
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e1.hex_fb.Thm_GlobalTheory_BundleExt_gm_eq_of_dense
import Theorems.hex_9f.hex_01.Thm_GlobalTheory_BundleExt_range_thick
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_BundleExt_square_of_flat
import Theorems.hex_29.hex_c5.Thm_GlobalTheory_CompletedPoint_exists_completed_point
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_05.hex_59.Thm_GlobalTheory_GenericExtend_gm_res_pullU
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_GenericIso_LevelIso_enough
import Theorems.hex_18.hex_5d.Thm_GlobalTheory_GenericIso_isDominant_of_flat
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_GenericIso_nonempty_pullback_generic
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_3b.hex_d1.Thm_GlobalTheory_geometricallyIntegral_of_isSemiAbelian
import Theorems.hex_5c.hex_75.Thm_GlobalTheory_isIntegral_left_of_isSemiAbelian
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isDominant_jK
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.BundleExt GlobalTheory.GenericExtend
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (D D' : DegData R (maximalIdeal R)) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ (U : Unif (maximalIdeal R) D A G) (U' : Unif (maximalIdeal R) D' A' G') (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre) (j : ∀ e : ℕ, thickObj R (maximalIdeal R) e G' ≅ thickObj R (maximalIdeal R) e G), GlobalTheory.GenericIso.LevelIso U.toUnifPre U'.toUnifPre hD j → ∀ (Φ : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G) (w : LB.Iso (U'.LG.L.pull (pullback.fst G'.hom (jK R))) (U.LG.L.pull (Φ.hom.left ≫ pullback.fst G.hom (jK R)))), GlobalTheory.GenericIso.GenericRel U.toUnifPre U'.toUnifPre hD j Φ w → ∀ ψ : G' ≅ G, IsMonHom ψ.hom → (Over.pullback (jK R)).map ψ.hom = Φ.hom → (∀ e : ℕ, (fstG (maximalIdeal R) e G').left ≫ ψ.hom.left = (j e).hom.left ≫ (fstG (maximalIdeal R) e G).left) → ∃ wL : LB.Iso U'.LG.L (U.LG.L.pull ψ.hom.left), wL.IsGen ∧ ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R (maximalIdeal R) e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG (maximalIdeal R) e G).left ((j e).hom.left (r z)) ∈ U.LG.L.U jL → (fstG (maximalIdeal R) e G').left (r z) ∈ U'.LG.L.U jL' → Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') = Geo.Tor.gw (U.w e) (r ≫ (j e).hom.left) z jM (fun _ => jL) * Geo.Tor.gw wL (r ≫ (fstG (maximalIdeal R) e G').left) z jL jL' := by
  have s2 := GlobalTheory.GenericIso.exists_unit_of_genericRel
  intro R _ _ _ hR D D' A A' G G' _ _ _ _ hG hG' U U' hD j hj Φ w hw ψ hψm hψK hψe
  have hR' := hR
  obtain ⟨_, -, _, hRc⟩ := hR'
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have hE := hj.enough hL.globalFns U.expand U'.expand
  have := hG'.smooth
  have : GeometricallyIntegral G'.hom := GlobalTheory.geometricallyIntegral_of_isSemiAbelian G'
  have : IsIntegral G'.left := GlobalTheory.isIntegral_left_of_isSemiAbelian G'
  have : IsPreimmersion (jK R) := IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have : Flat (jK R) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (nonZeroDivisors R))
  have : IsDominant (jK R) := ReciprocityTheory.ChartRestriction.G.DVR.isDominant_jK
  have hX : Geo.Tor.IsNormalScheme (Spec (CommRingCat.of R)) := GlobalTheory.IsNormalScheme.pred _
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Spec (CommRingCat.of R) ⟶ G'.left, e₀ = eSec G' := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Spec (CommRingCat.of R) ⟶ G.left, e₁ = eSec G := ⟨_, rfl⟩
  have he' : e₀ ≫ G'.hom = 𝟙 _ := he₀ ▸ Over.w η[G']
  have he'' : e₁ ≫ G.hom = 𝟙 _ := he₁ ▸ Over.w η[G]
  have hmon : e₀ ≫ ψ.hom.left = e₁ := by
    have := congrArg Over.Hom.left (IsMonHom.one_hom ψ.hom)
    rw [Over.comp_left] at this
    rw [he₀, he₁]
    exact this
  have top : ∀ (W : (Spec (CommRingCat.of R)).Opens), IsLocalRing.closedPoint R ∈ W → ∀ x, x ∈ W :=
    fun W h x => (IsLocalRing.specializes_closedPoint x).mem_open W.isOpen h
  have hF : Φ.hom.left ≫ pullback.fst G.hom (jK R) = (pullback.fst G'.hom (jK R)) ≫ ψ.hom.left := by
    rw [← hψK]
    exact pullback.lift_fst _ _ _
  have hN : (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).IsLB := LB.isLB_div (LB.isLB_pull U.LG.isLB _) U'.LG.isLB
  have hle : ∀ a : (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).ι,
      (pullback.fst G'.hom (jK R)) ⁻¹ᵁ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a ≤
        (U.LG.L.pull (Φ.hom.left ≫ pullback.fst G.hom (jK R))).U a.1 ⊓ (U'.LG.L.pull (pullback.fst G'.hom (jK R))).U (fun _ => a.2) := by
    intro a x hx
    refine ⟨mem_pull.2 ?_, mem_pull.2 hx.2⟩
    rw [hF, Scheme.Hom.comp_apply]
    exact mem_pull.1 hx.1
  let τ : ∀ a, Γ(pullback G'.hom (jK R), (pullback.fst G'.hom (jK R)) ⁻¹ᵁ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a)ˣ :=
    fun a => res (hle a) (w.s (a.1, fun _ => a.2))
  have gτ : ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G'.hom (jK R)) (z : Z) a,
      (pullback.fst G'.hom (jK R)) (r z) ∈ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a →
      gm r z _ (τ a) = Geo.Tor.gw w r z (a.1 PUnit.unit) (fun _ => a.2) :=
    fun Z r z a h => gm_res r z (hle a) h _
  have hτ : Compat (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L) (pullback.fst G'.hom (jK R)) τ := by
    intro Z r z a b ha hb
    rw [gτ Z r z a ha, gτ Z r z b hb]
    have ma : (Φ.hom.left ≫ pullback.fst G.hom (jK R)) (r z) ∈ U.LG.L.U (a.1 PUnit.unit) := by
      rw [hF, Scheme.Hom.comp_apply]; exact mem_pull.1 ha.1
    have mb : (Φ.hom.left ≫ pullback.fst G.hom (jK R)) (r z) ∈ U.LG.L.U (b.1 PUnit.unit) := by
      rw [hF, Scheme.Hom.comp_apply]; exact mem_pull.1 hb.1
    rw [(isGen_iff w).1 hw.1 Z r z (a.1 PUnit.unit) (b.1 PUnit.unit) (fun _ => a.2) (fun _ => b.2) ma mb
      (mem_pull.2 ha.2) (mem_pull.2 hb.2)]
    refine congrArg (· * _) ?_
    have e1 := gm_div_g (F := ψ.hom.left) (L := U.LG.L) (L' := U'.LG.L) (r ≫ (pullback.fst G'.hom (jK R))) z (a.1 PUnit.unit)
      (b.1 PUnit.unit) a.2 b.2 (mem_pull.1 ha.1) (mem_pull.1 hb.1) ha.2 hb.2
    have e2 := gm_pull_g U'.LG.L (pullback.fst G'.hom (jK R)) r z (fun _ => a.2) (fun _ => b.2) (mem_pull.2 ha.2) (mem_pull.2 hb.2)
    rw [e2, hF, ← Category.assoc]
    exact e1.symm
  obtain ⟨jL, hjL⟩ := exists_chart U.LG.isLB (e₁ (IsLocalRing.closedPoint R))
  obtain ⟨jL', hjL'⟩ := exists_chart U'.LG.isLB (e₀ (IsLocalRing.closedPoint R))
  have hc : IsAdicComplete ((maximalIdeal R).map (algebraMap R R)) R := by
    rw [show algebraMap R R = RingHom.id R from rfl, Ideal.map_id]; exact hRc
  have hsp : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [show algebraMap R R = RingHom.id R from rfl, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨v, hv1, -⟩ := s2 hL R (maximalIdeal R) hR D D' A A' G G' hG hG' U U' hD j hj hE Φ w hw R (e₀)
    (e₁) jL jL' hc (he'.trans hsp.symm) (he''.trans hsp.symm) (fun x _ => top _ hjL' x)
    (fun x _ => top _ hjL x) (fun e Z ρ r hr => by
      rw [← hψe e, ← Category.assoc, hr, Category.assoc, hmon])
  let a₀ : (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).ι := (fun _ => jL, jL')
  have ha₀ : ∀ x, e₀ x ∈ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a₀ := fun x =>
    ⟨mem_pull.2 (by rw [← Scheme.Hom.comp_apply, hmon]; exact top (e₁ ⁻¹ᵁ U.LG.L.U jL) hjL x),
      top (e₀ ⁻¹ᵁ U'.LG.L.U jL') hjL' x⟩
  have hle' : ∀ a, e₀ ⁻¹ᵁ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a ≤
      e₀ ⁻¹ᵁ ((LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a ⊓ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a₀) :=
    fun a x hx => ⟨hx, ha₀ x⟩
  let ρ : ∀ a, Γ(Spec (CommRingCat.of R), e₀ ⁻¹ᵁ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a)ˣ :=
    fun a => res (hle' a) (pullU (e₀) _ ((LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).g a a₀)) * res le_top v
  let eU : Spec (CommRingCat.of (FractionRing R)) ⟶ pullback G'.hom (jK R) :=
    pullback.lift (jK R ≫ e₀) (𝟙 _) (by rw [Category.assoc, he']; simp)
  have hw0 : eU ≫ (pullback.fst G'.hom (jK R)) = jK R ≫ e₀ := pullback.lift_fst _ _ _
  have hπ : eU ≫ pullback.snd G'.hom (jK R) = 𝟙 _ := pullback.lift_snd _ _ _
  have hq : ∀ y, (pullback.fst G'.hom (jK R)) (eU y) = e₀ (jK R y) := fun y => by
    rw [← Scheme.Hom.comp_apply, hw0, Scheme.Hom.comp_apply]
  obtain ⟨σ, hσg, hσ⟩ := GlobalTheory.GenExtendCompat.exists_gen_of_compat (jK R) hX G'.hom he' hN hw0 hπ hτ (ρ := ρ)
    (fun Z κ z a ha => by
      have h1 : (pullback.fst G'.hom (jK R)) ((κ ≫ eU) z) ∈ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a := by
        rw [Scheme.Hom.comp_apply, hq]; exact ha
      have h2 : (pullback.fst G'.hom (jK R)) ((κ ≫ eU) z) ∈ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U a₀ := by
        rw [Scheme.Hom.comp_apply, hq]; exact ha₀ _
      rw [hτ Z (κ ≫ eU) z a a₀ h1 h2, gτ Z (κ ≫ eU) z a₀ h2,
        hv1 Z (κ ≫ jK R) (κ ≫ eU) (by rw [Category.assoc, hw0, Category.assoc]) z]
      show _ = gm (κ ≫ jK R) z _ (res (hle' a) (pullU (e₀) _
        ((LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).g a a₀)) * res le_top v)
      rw [map_mul, gm_res_pullU (κ ≫ jK R) (e₀) z (hle' a) ha, gm_res (κ ≫ jK R) z le_top ha,
        Category.assoc, Category.assoc, hw0])
  refine ⟨⟨σ⟩, hσg, fun e Z r z jM jM' jL₁ jL₁' m₁ m₂ m₃ m₄ => ?_⟩
  obtain ⟨t₀⟩ := GlobalTheory.GenericIso.nonempty_pullback_generic (𝟙 G'.left) G'.hom (e₀ (IsLocalRing.closedPoint R))
  have : Nonempty ↥(pullback G'.hom (jK R)) := ⟨(pullback.snd (𝟙 G'.left) (pullback.fst G'.hom (jK R))).base t₀⟩
  have : IsDominant (pullback.fst G'.hom (jK R)) := GlobalTheory.GenericIso.isDominant_of_flat (pullback.fst G'.hom (jK R))
  have : IsSchemeTheoreticallyDominant (pullback.fst G'.hom (jK R)) := .of_isDominant _
  have hsp' : ∀ y : G'.left, G'.hom y ∈ PrimeSpectrum.zeroLocus ((maximalIdeal R : Ideal R) : Set R) →
      ∃ x, (fstG (maximalIdeal R) 0 G').left x = y := fun y hy => by
    rw [← range_thick R (maximalIdeal R) 0] at hy
    exact (Scheme.Pullback.range_fst G'.hom (thick R (maximalIdeal R) 0)).ge hy
  obtain ⟨x, hx⟩ := hsp' ((fstG (maximalIdeal R) e G').left (r z)) (by
    rw [← range_thick R (maximalIdeal R) e]
    exact (Scheme.Pullback.range_fst G'.hom (thick R (maximalIdeal R) e)).le ⟨r z, rfl⟩)
  obtain ⟨j₀, hj₀⟩ := exists_chart U.LG.isLB ((fstG (maximalIdeal R) 0 G).left ((j 0).hom.left x))
  obtain ⟨k₀, hk₀⟩ := exists_chart U'.LG.isLB ((fstG (maximalIdeal R) 0 G').left x)
  obtain ⟨B, _, _, g', g, hB, -, hg', hp, h₁, h₂, h₃, h₄, h₅⟩ :=
    GlobalTheory.CompletedPoint.exists_completed_point (maximalIdeal R) G G' (fun e => (j e).hom) (fun e => (hj e).2.1) x
      _ _ hj₀ hk₀
  obtain ⟨v, hv₁, hv₂⟩ := s2 hL R _ hR D D' A A' G G' hG hG' U U' hD j hj hE Φ w hw B g' g j₀ k₀ hB h₁ h₂ h₃ h₄ h₅
  have hvL : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (z : Z), ψ.hom.left (g' (ρ z)) ∈ U.LG.L.U j₀ →
      g' (ρ z) ∈ U'.LG.L.U k₀ →
      Geo.Tor.gw (⟨σ⟩ : LB.Iso U'.LG.L (U.LG.L.pull ψ.hom.left)) (ρ ≫ g') z j₀ k₀ = gm ρ z ⊤ v :=
    fun Z ρ z hj hk => gm_eq_of_dense (pullback.fst G'.hom (jK R)) g' (σ (fun _ => j₀, k₀)) v (fun Z ρ r z hr hz => by
        have hz' : (pullback.fst G'.hom (jK R)) (r z) ∈ (LB.div (U.LG.L.pull ψ.hom.left) U'.LG.L).U (fun _ => j₀, k₀) := by
          rw [← Scheme.Hom.comp_apply, hr]; exact hz
        rw [← hr, ← gm_pull r (pullback.fst G'.hom (jK R)) z _ hz']
        erw [hσ (fun _ => j₀, k₀)]
        rw [gτ Z r z _ hz']
        exact hv₁ Z ρ r hr z) ρ z ⟨mem_pull.2 hj, hk⟩
  exact square_of_flat D.toPre.P.isLB D'.toPre.P.isLB (hψe e) hD.w (U.w_gen e) (U'.w_gen e) hσg (hj e).2.2.1
    g' g j₀ k₀ v h₃ h₄ (h₅ e) hvL (hv₂ e) r z (hx ▸ hp) jM jM' jL₁ jL₁' m₁ m₂ m₃ m₄
end GlobalTheory
