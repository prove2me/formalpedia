-- Prove2me | Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:04:51.831569+00:00
-- url     : https://prove2.me/theorems/5a824f96-e29a-5226-9dc8-6f1734f8a434
-- title:
--   Moduli Finite Surjective Over Generic Family
-- statement:
--   Definitions and structural lemmas for Moduli Finite Surjective Over Generic Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ModuliFiniteSurjectiveOverGenericFamily.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_31.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfObj
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_a2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdealStatement
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_LevCover_RepTors_clopenCond
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8f.hex_76.Thm_GlobalTheory_LevCover_add_map_nsmul
import Theorems.hex_34.hex_a8.Thm_GlobalTheory_LevCover_add_map_zero
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_LevCover_exists_idem
import Theorems.hex_9d.hex_2d.Thm_GlobalTheory_LevCover_modN_of_mem_both
import Theorems.hex_12.hex_4f.Thm_GlobalTheory_LevCover_modN_smul_Mb
import Theorems.hex_0a.hex_3f.Thm_GlobalTheory_LevCover_nsmul_M_mem
import Theorems.hex_79.hex_f0.Thm_GlobalTheory_LevCover_range_subset_of_geom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Models_RZ_rt_coe
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_83.hex_30.Thm_GlobalTheory_T_exists_similitude_of_aut_mod_levelIdeal
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_exists_finiteEtale_latticeTorsionHom
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_70.hex_3b.Thm_GlobalTheory_tateIso_ev_eq_iff
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
namespace GlobalTheory.ModFam
open GlobalTheory.LevCover GlobalTheory.ObjPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {S S' : Scheme.{0}}
theorem exists_tate_of_lin (hc : l.A.Coprime l.M) {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIso D k Q act e) (α : D.La → Q)
    (hadd : ∀ a c, α (a + c) = α a * α c) (hker : ∀ a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La), α a = 1)
    (hlin : ∀ c a, α (c • a) = act c (α a)) (hinj : ∀ a, α a = 1 → a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ∃ I' : TateIso D k Q act e, I'.ζ l.A = I.ζ l.A ∧ (∀ a, I'.ev l.A a = I.ev l.A a) ∧
      ∀ a ∈ Mc l • (⊤ : Submodule (𝓞 E) D.La), α a = I'.ev l.M a := by
  have hN := M_pos l
  rcases Nat.eq_zero_or_pos (D.p + D.q) with h0 | hpq
  · have := D.fin
    have := D.proj
    have : Module.IsTorsionFree (𝓞 E) D.La := inferInstance
    have : Subsingleton D.La := Module.finrank_zero_iff.1 (D.rank.trans h0)
    refine ⟨I, rfl, fun _ => rfl, fun a _ => ?_⟩
    rw [Subsingleton.elim a 0, add_map_zero hadd, add_map_zero (I.add _)]
  have hpow : ∀ a, α a ^ l.M = 1 := fun a => by rw [← add_map_nsmul hadd, hker _ (nsmul_M_mem l a)]
  obtain ⟨f, hf⟩ : ∃ f : D.La →ₗ[𝓞 E] D.La, ∀ a, α a = I.ev l.M (f a) := by
    have hs : ∀ a, ∃ b, I.ev l.M b = α a := fun a => (I.onto _ hN _).1 (hpow a)
    choose s hs using hs
    let P : Submodule (𝓞 E) D.La := LinearMap.range (l.M • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))
    have hP : ∀ a b : D.La, P.mkQ a = P.mkQ b ↔ I.ev l.M a = I.ev l.M b := by
      intro a b
      rw [tateIso_ev_eq_iff I hN, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    let φ : D.La →ₗ[𝓞 E] D.La ⧸ P :=
      { toFun := fun a => P.mkQ (s a)
        map_add' := fun a b => by rw [← map_add, hP, I.add, hs, hs, hs, hadd]
        map_smul' := fun c a => by rw [RingHom.id_apply, ← map_smul, hP, I.lin, hs, hs, hlin] }
    haveI := D.proj
    obtain ⟨f, hf⟩ := Module.projective_lifting_property P.mkQ φ P.mkQ_surjective
    refine ⟨f, fun a => ?_⟩
    have h : P.mkQ (f a) = P.mkQ (s a) := LinearMap.congr_fun hf a
    rw [(hP _ _).1 h, hs]
  obtain ⟨ε, he, he'⟩ := exists_idem l
  obtain ⟨g, g1, g2, g3⟩ := GlobalTheory.T.exists_similitude_of_aut_mod_levelIdeal E H D l l.A f hpq l.A_pos hc fun x hx => by
    have h1 : ε • x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := hinj _ (by
      rw [hf, map_smul]; exact (I.ker _ hN _).2 (modN_smul_Mb l he hx))
    have h2 : x = ε • x + (1 - ε) • x := by rw [← add_smul, add_sub_cancel, one_smul]
    rw [h2]
    exact Submodule.add_mem _ h1 (Submodule.smul_mem_smul he' Submodule.mem_top)
  refine ⟨LevelTwist.twist I g ((SimAlg.sim_group E H D hpq).1 g), ?_, fun a => LevelTwist.ev_congr I l.A_pos (g2 a),
    fun a ha => ?_⟩
  · rw [LevelTwist.twist_ζ, LevelTwist.zeta_zpow_congr I l.A_pos g3, zpow_one]
  · rw [hf]
    exact (LevelTwist.ev_congr I hN (modN_of_mem_both l (g1 a)
      (Submodule.sub_mem _ (LevelTwist.map_mem_smul_top _ _ ha) (LevelTwist.map_mem_smul_top _ _ ha)))).symm
structure IsLev (l : Level H) (t : SAB H S) (T : Over S) (χ : D.La → (T ⟶ t.G)) : Prop where
  add : ∀ a c, χ (a + c) = χ a * χ c
  ker : ∀ a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La), χ a = 1
  lin : ∀ (k : Type) [Field k] [IsAlgClosed k] (z : Sp k ⟶ T.left) c a,
    z ≫ (χ (c • a)).left = z ≫ (χ a ≫ t.act.act c).left
  inj : ∀ (k : Type) [Field k] [IsAlgClosed k] (z : Sp k ⟶ T.left) a,
    z ≫ (χ a).left = z ≫ (1 : T ⟶ t.G).left → a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)
theorem toUnit_comp_left {T G : Over S} (σ : 𝟙_ (Over S) ⟶ G) : (toUnit T ≫ σ).left = T.hom ≫ σ.left := by
  rw [Over.comp_left, toUnit_left']
def objOfFull (hc : l.A.Coprime l.M) {n : ℕ} {β : RZ H n l.A →+* KA l}
    (hβ : IsInc (RZ H n l.A).subtype (KA l).val.toRingHom β) {s : S ⟶ Sp (KA l)} {t : SAB H S}
    {lev : D.La → (𝟙_ (Over S) ⟶ t.G)} (o : FullObj D (s ≫ spMap β) t lev) {χ : D.La → (𝟙_ (Over S) ⟶ t.G)}
    (hχ : IsLev l t (𝟙_ (Over S)) χ) : Obj D l (baseKA l) s where
  t := t
  proper := o.proper
  ample := o.ample
  ktriv := o.ktriv
  eta := χ
  eta_add := hχ.add
  eta_ker := hχ.ker
  etaA := lev
  etaA_add := o.add
  etaA_ker := o.ker
  geom k _ _ x δ hx := by
    have : CharZero k := (RingHom.charZero_iff δ.injective).1 inferInstance
    have hρ : β (RZ.rt H n l.A) = (baseKA l).ρ := Subtype.ext ((hβ _).trans (RZ.rt_coe _ _))
    have hζ : β (RZ.ze H n l.A) = (baseKA l).ζ := Subtype.ext (hβ _)
    obtain ⟨hd, I, hz, ha⟩ := o.geom k x (δ.comp β) (by rw [← Category.assoc, hx, spMap_comp])
    rw [RingHom.comp_apply, hρ] at hd
    rw [RingHom.comp_apply, hζ] at hz
    obtain ⟨I', h1, h2, h3⟩ := exists_tate_of_lin hc I (fun a => toUnit (Over.mk x) ≫ χ a)
      (fun a c => by rw [hχ.add, MonObj.comp_mul]) (fun a ha => by rw [hχ.ker a ha, MonObj.comp_one])
      (fun c a => Over.OverMorphism.ext ((toUnit_comp_left _).trans ((hχ.lin k x c a).trans
        ((toUnit_comp_left (T := Over.mk x) _).symm.trans (congrArg Over.Hom.left (Category.assoc _ _ _).symm)))))
      (fun a h => hχ.inj k x a ((toUnit_comp_left (T := Over.mk x) _).symm.trans
        ((congrArg (·.left) (h.trans (MonObj.comp_one _).symm)).trans (toUnit_comp_left _))))
    exact ⟨hd, I', by rw [h1, hz], fun a => (ha a).trans (h2 a).symm, h3⟩
theorem clopenCond_pt (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsAbelianScheme G) {n : ℕ}
    (hn : IsUnit (n : Γ(S, ⊤))) {T : Over S} (x y : T ⟶ G) (hx : x ^ n = 1) (hy : y ^ n = 1) :
    ClopenCond T fun _ h => h ≫ x = h ≫ y := by
  obtain ⟨Z, et, R⟩ := exists_finiteEtale_latticeTorsionHom S G n ℤ hG hn
  refine (RepTors.clopenCond (et := et) R (fun a : ℤ => x ^ a) (fun a : ℤ => y ^ a) (fun a c => zpow_add _ _ _)
    (fun a => by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow])
    (fun a c => zpow_add _ _ _)
    (fun a => by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy, one_zpow])).congr
    fun T' h => ⟨fun e a => ?_, fun e => by simpa using e 1⟩
  exact (map_zpow (preHom h) x a).trans ((congrArg (· ^ a) e).trans (map_zpow (preHom h) y a).symm)
theorem IsLev.closure {t : SAB H S} (hG : IsAbelianScheme t.G) (hn : IsUnit (l.M : Γ(S, ⊤))) {T Z V : Over S}
    {et : D.La → (Z ⟶ t.G)} (hadd : ∀ a c, et (a + c) = et a * et c) (hpow : ∀ a, et a ^ l.M = 1) (h : T ⟶ Z)
    (hh : IsLev l t T fun a => h ≫ et a) (i : V ⟶ Z) (hi : Set.range i.left ⊆ closure (Set.range h.left)) :
    IsLev l t V fun a => i ≫ et a := by
  refine ⟨fun a c => by rw [hadd, MonObj.comp_mul], fun a ha => ?_, fun k _ _ z c a => ?_, fun k _ _ z a e => ?_⟩
  · obtain ⟨U, hU, HU⟩ := clopenCond_pt t.G hG hn (et a) 1 (hpow a) (one_pow _)
    have := (HU V i).2 (hi.trans (closure_minimal
      ((HU T h).1 ((hh.ker a ha).trans (MonObj.comp_one _).symm)) hU))
    exact this.trans (MonObj.comp_one _)
  · have := t.act.hom c
    obtain ⟨U, hU, HU⟩ := clopenCond_pt t.G hG hn (et (c • a)) (et a ≫ t.act.act c) (hpow _)
      (by rw [← MonObj.pow_comp, hpow, MonObj.one_comp])
    have := (HU V i).2 (hi.trans (closure_minimal (range_subset_of_geom h U fun k _ _ x y =>
      (HU _ _).1 (Over.OverMorphism.ext (by simpa using hh.lin k y.left c a))) hU))
    beta_reduce at this ⊢
    rw [this, Category.assoc]
  · by_contra ha
    obtain ⟨U, -, HU⟩ := clopenCond_pt t.G hG hn (et a) 1 (hpow a) (one_pow _)
    have h1 : Set.range h.left ⊆ (U : Set Z.left)ᶜ := range_subset_of_geom h _ fun k _ _ x y => by
      rintro _ ⟨p, rfl⟩ hp
      have := (HU _ (y ≫ h)).2 (by
        rintro _ ⟨q, rfl⟩
        rwa [Subsingleton.elim (α := PrimeSpectrum k) q p])
      refine ha (hh.inj k y.left a ?_)
      beta_reduce at this
      rw [MonObj.comp_one, Category.assoc, ← MonObj.comp_one y] at this
      exact congrArg (·.left) this
    let y : Over.mk (z ≫ V.hom) ⟶ V := Over.homMk z rfl
    have h2 := (HU _ (y ≫ i)).1 (by
      beta_reduce
      rw [MonObj.comp_one, Category.assoc, ← MonObj.comp_one y]
      exact Over.OverMorphism.ext e)
    let p : Sp k := (default : PrimeSpectrum k)
    exact closure_minimal h1 U.isOpen.isClosed_compl (hi ⟨z p, rfl⟩) (h2 ⟨p, by simp [y]⟩)
end GlobalTheory.ModFam


