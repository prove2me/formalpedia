-- Prove2me | solution 1 for GlobalTheory.ArcUnique.eq_of_hasArcData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:08:40.77305+00:00
-- url     : https://prove2.me/submissions/60ba91bf-b8d0-4427-8cbf-79a0947b0f6a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_30.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnessesStatement
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoDataStatement
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Theorems.hex_63.hex_31.Thm_GlobalTheory_ArcUnique_IsFibre_precomp
import Theorems.hex_07.hex_f7.Thm_GlobalTheory_ArcUnique_points_eq
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_ArcUnique_exists_isFibre
import Theorems.hex_cb.hex_1d.Thm_GlobalTheory_ArcUnique_match_of_wit
import Theorems.hex_f4.hex_97.Thm_GlobalTheory_ArcUnique_isPullGtF_of_transport
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_13.hex_00.Thm_GlobalTheory_ArcTransport_exists_transport
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_79.hex_48.Thm_GlobalTheory_InducingAut_exists_transport
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_c0.hex_bc.Thm_GlobalTheory_T_degenerationData_iso_of_two_witnesses
import Theorems.hex_fb.hex_12.Thm_GlobalTheory_T_exists_generic_iso_of_uniformisations_isoData
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_c0.hex_c3.Thm_GlobalTheory_UU_Lvl_precomp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport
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
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H}
namespace GlobalTheory.ArcUnique
theorem _root_.solution : Laws → Laws2 → Laws3 → Laws4 → Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (I : Ideal R) (f : O' →+* R) (u : R), AdmBase R I → I ≠ ⊤ → Function.Injective f → ∀ (χ χ' : Sp R ⟶ Y.X) (y y' : Sp (FractionRing R) ⟶ Xo.XF c), y ≫ Y.j = jK R ≫ χ → y' ≫ Y.j = jK R ≫ χ' → χ ≫ Y.s = spMap f ≫ spMap b → χ' ≫ Y.s = spMap f ≫ spMap b → Y.HasArcData a I f u χ → Y.HasArcData a I f u χ' → χ = χ' := by
  intro h1 h2 h3 h4 h5 E _ _ _ H D l Xo c W₀ Y O' _ _ _ b a R _ _ _ _ I f u hR hI hf χ χ' y y' hy hy' hs hs' hχ hχ'
  let _ := H.starRing
  obtain ⟨W⟩ := (Y.hasArcData_iff a I f u χ).1 hχ
  obtain ⟨W'⟩ := (Y.hasArcData_iff a I f u χ').1 hχ'
  obtain ⟨hD, he, hact, w', hφ, hw, T⟩ := GlobalTheory.T.degenerationData_iso_of_two_witnesses h1 h2 h5 E H D l Xo c W₀ Y O' b a R I f u hR hI hf χ χ' W W'
  obtain ⟨ψ, mψ, hL, hQ, hO⟩ := GlobalTheory.T.exists_generic_iso_of_uniformisations_isoData h1 h2 R I hR hI W.P.D W'.P.D W.P.A W'.P.A W.t.G W'.t.G W.t.semi W'.t.semi
    W.P.U W'.P.U hD
  have hψ := hO (𝓞 E) W.P.oD W'.P.oD W.P.oA W'.P.oA _ _ W.P.lin W'.P.lin (fun x z => by
    obtain ⟨z, rfl⟩ := W'.e.surjective z
    rw [← map_smul, he, he, map_smul]) hact
  obtain ⟨φ, eφ, fφ⟩ := exists_isFibre W hy
  obtain ⟨φ', eφ', fφ'⟩ := exists_isFibre W' hy'
  have fψ := fφ.precomp W.P.A.isLB W'.P.A.isLB (act' := W'.P.oA.act) (isGrpPullback_of_iso ψ)
    (fun x => by rw [← Over.comp_left, hψ, Over.comp_left]) hL
  rw [Category.id_comp] at fψ
  let F := AlgebraicClosure (FractionRing R)
  let g : O' →+* F := ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))).comp f
  have hinj : Function.Injective ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))) :=
    (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  have hg : Function.Injective g := hinj.comp hf
  letI : Algebra (FractionRing O') F := (IsFractionRing.lift (K := FractionRing O') hg).toAlgebra
  have hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) =
      algebraMap (FractionRing R) F (algebraMap R _ (f x)) :=
    fun x => IsFractionRing.lift_algebraMap (K := FractionRing O') hg x
  let j : Sp F ⟶ Sp (FractionRing R) := jFK (R := R) F
  have lev : ∀ (k : ℕ) (p₀ : QkPt a.D₀ (FractionRing O') k) (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G), 1 ≤ k → k ∣ l.M' →
      ((k = l.A ∧ ∃ v, HEq p₀ (a.etaA v) ∧ σ = Y.oF.etaA v) ∨
        (k = l.M ∧ ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
          HEq p₀ (a.eta v) ∧ σ = Y.oF.eta v)) →
      ∀ x : Over.mk j ⟶ W'.P.A.A, x.left ≫ ψ.hom.left ≫ φ = j ≫ y ≫ σ.left → x.left ≫ φ' = j ≫ y' ≫ σ.left := by
    intro k p₀ σ hk hd hσ x hx
    obtain ⟨q₀, hq₀, -⟩ := TorusExt.existsUnique_qkExt a.bimult (algebraMap (FractionRing O') F) (by ext; rfl) p₀
    obtain ⟨q, hq⟩ := MatchRigid.exists_transport (match_of_wit W) hF rfl h1.globalFns hd q₀
    obtain ⟨q', hq'⟩ := MatchRigid.exists_transport (match_of_wit W') hF rfl h1.globalFns hd q₀
    have t₁ := (W.spec.2.2.2.2.2 F _ hF rfl).2 (j ≫ y) (by rw [Category.assoc, hy]) k p₀ σ hσ q₀ q (x ≫ ψ.hom) hq₀
      hq.1 hq.2 (by
        rw [← eφ, Over.comp_left, Category.assoc, Category.assoc]
        exact (by simpa only [Category.assoc] using congrArg (· ≫ Y.m.φ) hx))
    have t₂ := (hQ F k hk q q' x (by rw [hq'.1, hq.1, ← he, AddEquiv.symm_apply_apply])
      (isPullGtF_of_transport W W' hD he w' hφ hw T hq.2 hq'.2)).2 t₁
    have w₀ : (j ≫ y' ≫ σ.left) ≫ Y.oF.t.G.hom = j ≫ y' := by
      rw [Category.assoc, Category.assoc, Over.w]
      exact congrArg _ (Category.comp_id _)
    let x' : Over.mk j ⟶ W'.P.A.A := Over.homMk (fφ'.1.1.lift (j ≫ y' ≫ σ.left) j w₀) (fφ'.1.1.lift_snd _ _ _)
    have hx' : x'.left ≫ φ' = j ≫ y' ≫ σ.left := fφ'.1.1.lift_fst _ _ _
    have t₃ := (W'.spec.2.2.2.2.2 F _ hF rfl).2 (j ≫ y') (by rw [Category.assoc, hy']) k p₀ σ hσ q₀ q' x' hq₀
      hq'.1 hq'.2 (by
        rw [← eφ']
        exact (by simpa only [Category.assoc] using congrArg (· ≫ Y.m.φ) hx'))
    obtain ⟨τ, hτ, -⟩ := TorsionIso.torsion_eq ⟨h1, h2, h3, h4, h5⟩ R I hR W'.P.D W'.P.A W'.t.G W'.t.semi W'.P.U F k hk
    rw [((hτ _ _).1 t₂).trans ((hτ _ _).1 t₃).symm]
    exact hx'
  have hm : Mono (spMap (c.V W₀).subtype) := by
    have : IsPreimmersion (spMap (c.V W₀).subtype) :=
      IsPreimmersion.of_isLocalization (R := c.V W₀) (S := c.F) (nonZeroDivisors _)
    infer_instance
  have sn : ∀ {z : Sp (FractionRing R) ⟶ Xo.XF c} {ξ : Sp R ⟶ Y.X}, z ≫ Y.j = jK R ≫ ξ →
      (z ≫ pullback.snd _ _) ≫ spMap (c.V W₀).subtype = jK R ≫ ξ ≫ Y.s := fun {z ξ} hz => by
    rw [← Y.jQ_over, Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (jK R), ← hz, Model.j,
      Category.assoc, Category.assoc]
  have key : j ≫ y = j ≫ y' := points_eq Xo c Y.oF Y.m0 j W'.P.A.isLB fψ fφ'
    ((cancel_mono (spMap (c.V W₀).subtype)).1 (by rw [sn hy, sn hy', hs, hs']))
    (fun v => lev _ (a.etaA v) _ l.A_pos (Nat.dvd_lcm_right _ _) (Or.inl ⟨rfl, v, HEq.rfl, rfl⟩))
    (fun v hv => lev _ (a.eta v) _ (le_trans (by norm_num) l.three_le) (Nat.dvd_lcm_left _ _)
      (Or.inr ⟨rfl, v, hv, HEq.rfl, rfl⟩))
  have := ThetaDescent.isProper_of_isProjOver Y.proj
  have : IsDominant (j ≫ jK R) := by
    have e : j ≫ jK R = spMap ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))) :=
      (Spec.map_comp _ _).symm
    rw [e]
    exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 hinj).le.trans bot_le)⟩
  refine ext_of_isDominant_of_isSeparated Y.s (hs.trans hs'.symm) (j ≫ jK R) ?_
  rw [Category.assoc, Category.assoc, ← hy, ← hy', ← Category.assoc, key, Category.assoc]
end GlobalTheory.ArcUnique
