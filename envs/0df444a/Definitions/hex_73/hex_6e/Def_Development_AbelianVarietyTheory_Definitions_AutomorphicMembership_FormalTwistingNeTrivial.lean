-- Prove2me | Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:45.071597+00:00
-- url     : https://prove2.me/theorems/736e7179-0a4f-5142-8297-d0c84fbb9b9b
-- title:
--   Formal Twisting Ne Trivial
-- statement:
--   Definitions and structural lemmas for Formal Twisting Ne Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormalTwistingNeTrivial.lean

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_02.hex_08.Thm_GlobalTheory_ProjSpace_baseChange_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_Vert_smallCls_eq_iff
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
namespace GlobalTheory.FormalPic
section Iso
variable {X Y : Scheme.{0}} {A B C : LB X}
theorem isGen_iso_iff (u : LB.Iso A B) : u.IsGen ↔ ∀ (x : X) (p q : B.ι × A.ι), x ∈ B.U p.1 ⊓ A.U p.2 → x ∈ B.U q.1 ⊓ A.U q.2 →
    gm (𝟙 X) x (B.U p.1 ⊓ A.U p.2) (u.s p) =
      gm (𝟙 X) x _ (B.g p.1 q.1) * (gm (𝟙 X) x _ (A.g p.2 q.2))⁻¹ * gm (𝟙 X) x (B.U q.1 ⊓ A.U q.2) (u.s q) := by
  refine (isGen_iff_germ u).trans (forall₃_congr fun x p q => forall₂_congr fun hp hq => ?_)
  rw [gm_div' B A (𝟙 X) x p q hp hq]
  rfl
theorem gm_congr {U V : X.Opens} {a : Γ(X, U)ˣ} {b : Γ(X, V)ˣ} {W : X.Opens} {c : Γ(X, W)ˣ}
    (h : ∀ x ∈ U ⊓ V ⊓ W, gm (𝟙 X) x U a = gm (𝟙 X) x V b * gm (𝟙 X) x W c) (f : Y ⟶ X) (y : Y)
    (hy : f y ∈ U ⊓ V ⊓ W) : gm f y U a = gm f y V b * gm f y W c := by
  have e : res (inf_le_left.trans inf_le_left : U ⊓ V ⊓ W ≤ U) a =
      res (inf_le_left.trans inf_le_right : U ⊓ V ⊓ W ≤ V) b * res (inf_le_right : U ⊓ V ⊓ W ≤ W) c :=
    unit_ext fun x hx => by rw [map_mul, gm_res _ x _ hx, gm_res _ x _ hx, gm_res _ x _ hx]; exact h x hx
  have := congrArg (gm f y _) e
  rwa [map_mul, gm_res _ y _ hy, gm_res _ y _ hy, gm_res _ y _ hy] at this
theorem exists_trans (hA : A.IsLB) (hB : B.IsLB) (hC : C.IsLB) {u : LB.Iso A B} {v : LB.Iso B C} (hu : u.IsGen)
    (hv : v.IsGen) : ∃ w : LB.Iso A C, w.IsGen ∧ ∀ (Y : Scheme.{0}) (f : Y ⟶ X) (y : Y) (a : A.ι) (b : B.ι) (c : C.ι),
      f y ∈ A.U a → f y ∈ B.U b → f y ∈ C.U c → gm f y (C.U c ⊓ A.U a) (w.s (c, a)) =
        gm f y (C.U c ⊓ B.U b) (v.s (c, b)) * gm f y (B.U b ⊓ A.U a) (u.s (b, a)) := by
  rw [isGen_iso_iff] at hu hv
  have glue : ∀ (c : C.ι) (a : A.ι), ∃ s : Γ(X, C.U c ⊓ A.U a)ˣ, ∀ (x : X) (b : B.ι), x ∈ A.U a → x ∈ B.U b → x ∈ C.U c →
      gm (𝟙 X) x _ s = gm (𝟙 X) x (C.U c ⊓ B.U b) (v.s (c, b)) * gm (𝟙 X) x (B.U b ⊓ A.U a) (u.s (b, a)) := by
    intro c a
    have l₁ : ∀ b, C.U c ⊓ A.U a ⊓ B.U b ≤ C.U c ⊓ B.U b := fun b x hx => ⟨hx.1.1, hx.2⟩
    have l₂ : ∀ b, C.U c ⊓ A.U a ⊓ B.U b ≤ B.U b ⊓ A.U a := fun b x hx => ⟨hx.2, hx.1.2⟩
    have val : ∀ b, ∀ x ∈ C.U c ⊓ A.U a ⊓ B.U b, gm (𝟙 X) x _ (res (l₁ b) (v.s (c, b)) * res (l₂ b) (u.s (b, a))) =
        gm (𝟙 X) x (C.U c ⊓ B.U b) (v.s (c, b)) * gm (𝟙 X) x (B.U b ⊓ A.U a) (u.s (b, a)) := fun b x hx =>
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ x _ hx _) (gm_res _ x _ hx _))
    obtain ⟨s, hs⟩ := glue_unit (C.U c ⊓ A.U a) (fun b => C.U c ⊓ A.U a ⊓ B.U b) (fun _ => inf_le_left)
      (fun x hx => by
        obtain ⟨b, hb⟩ := exists_chart hB x
        exact Opens.mem_iSup.2 ⟨b, hx, hb⟩)
      (fun b => res (l₁ b) (v.s (c, b)) * res (l₂ b) (u.s (b, a))) (fun b b' x hx => by
        rw [val b x hx.1, val b' x hx.2, hu x (b, a) (b', a) (l₂ b hx.1) (l₂ b' hx.2),
          hv x (c, b) (c, b') (l₁ b hx.1) (l₁ b' hx.2), gm_self hA (𝟙 X) x hx.1.1.2, gm_self hC (𝟙 X) x hx.1.1.1,
          inv_one, mul_one, one_mul, mul_mul_mul_comm, inv_mul_cancel, one_mul])
    refine ⟨s, fun x b ha hb hc => ?_⟩
    have hx : x ∈ C.U c ⊓ A.U a ⊓ B.U b := ⟨⟨hc, ha⟩, hb⟩
    exact (gm_res (𝟙 X) x inf_le_left hx s).symm.trans ((congrArg (gm (𝟙 X) x _) (hs b)).trans (val b x hx))
  choose s hs using glue
  refine ⟨⟨fun p => s p.1 p.2⟩, (isGen_iso_iff _).2 fun x p q hp hq => ?_, fun Y f y a b c ha hb hc =>
    gm_congr (fun x hx => hs c a x b hx.1.1.2 hx.2.1 hx.1.1.1) f y ⟨⟨⟨hc, ha⟩, hc, hb⟩, hb, ha⟩⟩
  obtain ⟨b, hb⟩ := exists_chart hB x
  refine (hs p.1 p.2 x b hp.2 hb hp.1).trans (Eq.trans ?_ (congrArg _ (hs q.1 q.2 x b hq.2 hb hq.1).symm))
  rw [hu x (b, p.2) (b, q.2) ⟨hb, hp.2⟩ ⟨hb, hq.2⟩, hv x (p.1, b) (q.1, b) ⟨hp.1, hb⟩ ⟨hq.1, hb⟩,
    gm_self hB (𝟙 X) x hb, inv_one, mul_one, one_mul, mul_mul_mul_comm]
end Iso
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
structure FLB : Type 1 where

  ι : Type

  U : ∀ e, ι → (X e).Opens

  g : ∀ e a b, Γ(X e, U e a ⊓ U e b)ˣ
  isLB : ∀ e, LB.IsLB ⟨ι, U e, g e⟩
  U_eq : ∀ e a, U e a = i e ⁻¹ᵁ U (e + 1) a
  g_eq : ∀ e a b, g e a b = res (U := i e ⁻¹ᵁ (U (e + 1) a ⊓ U (e + 1) b))
    (le_inf (inf_le_left.trans (U_eq e a).le) (inf_le_right.trans (U_eq e b).le)) (pullU (i e) _ (g (e + 1) a b))
variable {i}
theorem eq_res_pullU_iff {Y Z : Scheme.{0}} (f : Z ⟶ Y) {U : Y.Opens} {V : Z.Opens} (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Z, V)ˣ)
    (b : Γ(Y, U)ˣ) : a = res h (pullU f U b) ↔ ∀ z ∈ V, gm (𝟙 Z) z V a = gm f z U b := by
  have e : ∀ z ∈ V, gm (𝟙 Z) z V (res h (pullU f U b)) = gm f z U b := fun z hz =>
    (gm_res _ z h hz _).trans ((gm_pull (𝟙 Z) f z U (h hz) b).trans (by rw [Category.id_comp]))
  exact ⟨fun H z hz => H ▸ e z hz, fun H => unit_ext fun z hz => (H z hz).trans (e z hz).symm⟩
namespace FLB
abbrev lb (L : FLB i) (e : ℕ) : LB (X e) := ⟨L.ι, L.U e, L.g e⟩
theorem mem_succ (L : FLB i) {e : ℕ} {a : L.ι} {x : X e} (h : x ∈ L.U e a) : i e x ∈ L.U (e + 1) a := (L.U_eq e a).le h
def Compat {L M : FLB i} (u : ∀ e, LB.Iso (L.lb e) (M.lb e)) : Prop :=
  ∀ e (p : M.ι × L.ι), (u e).s p = res (U := i e ⁻¹ᵁ (M.U (e + 1) p.1 ⊓ L.U (e + 1) p.2))
    (le_inf (inf_le_left.trans (M.U_eq e p.1).le) (inf_le_right.trans (L.U_eq e p.2).le)) (pullU (i e) _ ((u (e + 1)).s p))
theorem compat_iff {L M : FLB i} (u : ∀ e, LB.Iso (L.lb e) (M.lb e)) : Compat u ↔ ∀ e (p : M.ι × L.ι), ∀ x ∈ M.U e p.1 ⊓ L.U e p.2,
    gm (𝟙 _) x (M.U e p.1 ⊓ L.U e p.2) ((u e).s p) = gm (i e) x (M.U (e + 1) p.1 ⊓ L.U (e + 1) p.2) ((u (e + 1)).s p) :=
  forall₂_congr fun _ _ => eq_res_pullU_iff _ _ _ _
def Iso (L M : FLB i) : Prop := ∃ u : ∀ e, LB.Iso (L.lb e) (M.lb e), (∀ e, (u e).IsGen) ∧ Compat u
def reindex (L : FLB i) {κ : Type} (j : κ → L.ι) (h : ∀ e (x : X e), ∃ k, x ∈ L.U e (j k)) : FLB i where
  ι := κ
  U e k := L.U e (j k)
  g e k l := L.g e (j k) (j l)
  isLB e := ⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 (h e x), fun _ => (L.isLB e).g_self _,
    fun _ _ _ => (L.isLB e).cocycle _ _ _⟩
  U_eq e k := L.U_eq e (j k)
  g_eq e k l := L.g_eq e (j k) (j l)
theorem reindex_iso (L : FLB i) {κ : Type} (j : κ → L.ι) (h : ∀ e (x : X e), ∃ k, x ∈ L.U e (j k)) :
    (L.reindex j h).Iso L := by
  refine ⟨fun e => ⟨fun p => L.g e p.1 (j p.2)⟩, fun e => (isGen_iso_iff _).2 fun x p q hp hq => ?_,
    fun e p => L.g_eq e p.1 (j p.2)⟩
  have a := gm_cocycle (L.isLB e) (𝟙 _) x hp.1 hq.1 hq.2
  have b := gm_cocycle (L.isLB e) (𝟙 _) x hp.1 hp.2 hq.2
  exact (eq_mul_inv_of_mul_eq (b.trans a.symm)).trans (mul_right_comm _ _ _)
theorem Iso.refl (L : FLB i) : L.Iso L := L.reindex_iso id fun e => exists_chart (L.isLB e)
theorem Iso.symm {L M : FLB i} (h : L.Iso M) : M.Iso L := by
  obtain ⟨u, hu, hc⟩ := h
  have le : ∀ e (p : L.ι × M.ι), L.U e p.1 ⊓ M.U e p.2 ≤ M.U e p.2 ⊓ L.U e p.1 := fun e p y hy => ⟨hy.2, hy.1⟩
  have v : ∀ e {Z : Scheme.{0}} (f : Z ⟶ X e) (z : Z) (p : L.ι × M.ι), f z ∈ L.U e p.1 ⊓ M.U e p.2 →
      gm f z (L.U e p.1 ⊓ M.U e p.2) (res (le e p) ((u e).s (p.2, p.1)))⁻¹ =
      (gm f z (M.U e p.2 ⊓ L.U e p.1) ((u e).s (p.2, p.1)))⁻¹ := fun e Z f z p hp =>
    (map_inv _ _).trans (congrArg (·⁻¹) (gm_res _ z _ hp _))
  refine ⟨fun e => ⟨fun p => (res (le e p) ((u e).s (p.2, p.1)))⁻¹⟩, fun e => (isGen_iso_iff _).2 fun x p q hp hq => ?_,
    (compat_iff _).2 fun e p x hx => ?_⟩
  · refine (v e _ x p hp).trans (Eq.trans ?_ (congrArg _ (v e _ x q hq).symm))
    refine (congrArg (·⁻¹) ((isGen_iso_iff _).1 (hu e) x (p.2, p.1) (q.2, q.1) (le e p hp) (le e q hq))).trans ?_
    simp only [mul_inv, inv_inv]
    exact congrArg (· * _) (mul_comm _ _)
  · exact (v e _ x p hx).trans ((congrArg (·⁻¹) ((compat_iff u).1 hc e (p.2, p.1) x (le e p hx))).trans
      (v (e + 1) _ x p ⟨L.mem_succ hx.1, M.mem_succ hx.2⟩).symm)
theorem Iso.trans {L M N : FLB i} (h : L.Iso M) (h' : M.Iso N) : L.Iso N := by
  obtain ⟨u, hu, hc⟩ := h
  obtain ⟨v, hv, hd⟩ := h'
  choose w hw hg using fun e => exists_trans (L.isLB e) (M.isLB e) (N.isLB e) (hu e) (hv e)
  refine ⟨w, hw, (compat_iff _).2 fun e p x hx => ?_⟩
  obtain ⟨b, hb⟩ := exists_chart (M.isLB e) x
  exact (hg e _ (𝟙 _) x p.2 b p.1 hx.2 hb hx.1).trans ((congrArg₂ (· * ·)
    ((compat_iff v).1 hd e (p.1, b) x ⟨hx.1, hb⟩) ((compat_iff u).1 hc e (b, p.2) x ⟨hb, hx.2⟩)).trans
    (hg (e + 1) _ (i e) x p.2 b p.1 (L.mem_succ hx.2) (M.mem_succ hb) (N.mem_succ hx.1)).symm)
instance setoid : Setoid (FLB i) := ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
def ofPull (L : LB Y) (hL : L.IsLB) : FLB i :=
  have hU : ∀ e (a : PUnit → L.ι), (L.pull (q e)).U a = i e ⁻¹ᵁ (L.pull (q (e + 1))).U a := fun e a => by
    ext x
    refine mem_pull.trans (Iff.trans ?_ (mem_pull (F := q (e + 1)) (x := i e x)).symm)
    rw [← hq e]; rfl
  { ι := PUnit → L.ι
    U e := (L.pull (q e)).U
    g e := (L.pull (q e)).g
    isLB e := pull_isLB hL (q e)
    U_eq := hU
    g_eq e a b := (eq_res_pullU_iff _ _ _ _).2 fun x hx => by
      refine (gm_pull_g L (q e) (𝟙 _) x a b hx.1 hx.2).trans
        (Eq.trans ?_ (gm_pull_g L (q (e + 1)) (i e) x a b ((hU e a).le hx.1) ((hU e b).le hx.2)).symm)
      rw [Category.id_comp, hq] }
theorem iso_of_chartPull {L M : FLB i} {A B : LB Y} (a : L.ι → A.ι) (b : M.ι → B.ι)
    (la : ∀ e k, L.U e k ≤ q e ⁻¹ᵁ A.U (a k)) (lb : ∀ e k, M.U e k ≤ q e ⁻¹ᵁ B.U (b k))
    (ga : ∀ e (x : X e) k l, x ∈ L.U e k → x ∈ L.U e l → gm (𝟙 _) x _ (L.g e k l) = gm (q e) x _ (A.g (a k) (a l)))
    (gb : ∀ e (x : X e) k l, x ∈ M.U e k → x ∈ M.U e l → gm (𝟙 _) x _ (M.g e k l) = gm (q e) x _ (B.g (b k) (b l)))
    (hq : ∀ e, i e ≫ q (e + 1) = q e) (h : LBIso A B) : L.Iso M := by
  obtain ⟨w, hw⟩ := h
  have le : ∀ e (p : M.ι × L.ι), M.U e p.1 ⊓ L.U e p.2 ≤ q e ⁻¹ᵁ (B.U (b p.1) ⊓ A.U (a p.2)) := fun e p y hy =>
    ⟨lb e _ hy.1, la e _ hy.2⟩
  have v : ∀ e {Z : Scheme.{0}} (f : Z ⟶ X e) (z : Z) (p : M.ι × L.ι), f z ∈ M.U e p.1 ⊓ L.U e p.2 →
      gm f z (M.U e p.1 ⊓ L.U e p.2) (res (le e p) (pullU (q e) _ (w.s (b p.1, a p.2)))) =
      gm (f ≫ q e) z (B.U (b p.1) ⊓ A.U (a p.2)) (w.s (b p.1, a p.2)) := fun e Z f z p hp =>
    (gm_res f z _ hp _).trans (gm_pull f (q e) z _ (le e p hp) _)
  refine ⟨fun e => ⟨fun p => res (le e p) (pullU (q e) _ (w.s (b p.1, a p.2)))⟩,
    fun e => (isGen_iso_iff _).2 fun x p r hp hr => ?_, (compat_iff _).2 fun e p x hx => ?_⟩
  · refine (v e _ x p hp).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (fun s t => s * t⁻¹)
      (gb e x _ _ hp.1 hr.1) (ga e x _ _ hp.2 hr.2)) (v e _ x r hr)).symm)
    rw [Category.id_comp]
    have hm : q e x ∈ B.U (b p.1) ⊓ A.U (a p.2) ⊓ (B.U (b r.1) ⊓ A.U (a r.2)) := ⟨le e p hp, le e r hr⟩
    have := congrArg (gm (q e) x (B.U (b p.1) ⊓ A.U (a p.2) ⊓ (B.U (b r.1) ⊓ A.U (a r.2))))
      (hw (b p.1, a p.2) (b r.1, a r.2))
    exact (gm_res _ x _ hm _).symm.trans (this.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      (gm_div A B (q e) x (b p.1, a p.2) (b r.1, a r.2) hm) (gm_res _ x _ hm _))))
  · refine (v e _ x p hx).trans (Eq.trans ?_ (v (e + 1) _ x p ⟨M.mem_succ hx.1, L.mem_succ hx.2⟩).symm)
    rw [Category.id_comp, hq]
theorem ofPull_iso {A B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (h : LBIso A B) : (ofPull q hq A hA).Iso (ofPull q hq B hB) :=
  iso_of_chartPull q (fun J => J ⟨⟩) (fun J => J ⟨⟩) (fun _ _ _ hx => mem_pull.1 hx) (fun _ _ _ hx => mem_pull.1 hx)
    (fun e x k l hk hl => (Geo.Tor.chartPullPull A (q e) (q e) rfl).g x k l hk hl)
    (fun e x k l hk hl => (Geo.Tor.chartPullPull B (q e) (q e) rfl).g x k l hk hl) hq h
end FLB
variable (i) in

structure FLBOn (κ : Type) : Type where

  U : ∀ e, κ → (X e).Opens

  g : ∀ e a b, Γ(X e, U e a ⊓ U e b)ˣ
  isLB : ∀ e, LB.IsLB ⟨κ, U e, g e⟩
  U_eq : ∀ e a, U e a = i e ⁻¹ᵁ U (e + 1) a
  g_eq : ∀ e a b, g e a b = res (U := i e ⁻¹ᵁ (U (e + 1) a ⊓ U (e + 1) b))
    (le_inf (inf_le_left.trans (U_eq e a).le) (inf_le_right.trans (U_eq e b).le)) (pullU (i e) _ (g (e + 1) a b))
def FLBOn.toFLB {κ : Type} (L : FLBOn i κ) : FLB i := ⟨κ, L.U, L.g, L.isLB, L.U_eq, L.g_eq⟩
def FLB.toOn (L : FLB i) : FLBOn i L.ι := ⟨L.U, L.g, L.isLB, L.U_eq, L.g_eq⟩
instance small_quotient : Small.{0} (Quotient (FLB.setoid (i := i))) := by
  refine small_of_surjective (α := FLBOn i (Σ e, X e)) (f := fun p => Quotient.mk _ p.toFLB) fun c => ?_
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  choose j hj using fun x : Σ e, X e => exists_chart (L.isLB x.1) x.2
  have h : ∀ e (x : X e), ∃ k, x ∈ L.U e (j k) := fun e x => ⟨⟨e, x⟩, hj ⟨e, x⟩⟩
  exact ⟨(L.reindex j h).toOn, Quotient.sound (L.reindex_iso j h)⟩
variable (i) in

def FPic : Type := Shrink.{0} (Quotient (FLB.setoid (i := i)))
def fcls (L : FLB i) : FPic i := equivShrink _ (Quotient.mk _ L)
theorem fcls_eq_iff {L M : FLB i} : fcls L = fcls M ↔ L.Iso M :=
  (equivShrink _).injective.eq_iff.trans (Quotient.eq (r := FLB.setoid))
def level (e : ℕ) (c : FPic i) : SmallPic (X e) :=
  Quotient.lift (s := FLB.setoid) (fun L : FLB i => smallCls (L.lb e) (L.isLB e))
    (fun _ _ h => (smallCls_eq_iff _ _).2 (h.elim fun u hu => ⟨u e, hu.1 e⟩)) ((equivShrink _).symm c)
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
def fpull (c : SmallPic Y) : FPic i :=
  Quotient.lift (s := CechPic.setoid Y) (fun A => fcls (FLB.ofPull q hq A.1 A.2))
    (fun A B h => fcls_eq_iff.2 (FLB.ofPull_iso q hq A.2 B.2 h)) (smallPicEquiv Y c)
section Projective
open GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
def projTrans (e : ℕ) : PSpace (R ⧸ I ^ (e + 1)) N ⟶ PSpace (R ⧸ I ^ (e + 1 + 1)) N :=
  baseChange N (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))))
theorem projTrans_comp (e : ℕ) : projTrans I N e ≫ baseChange N (Ideal.Quotient.mk (I ^ (e + 1 + 1))) =
    baseChange N (Ideal.Quotient.mk (I ^ (e + 1))) := by
  rw [projTrans, ← baseChange_comp, Ideal.Quotient.factor_comp_mk]
def formalTwistingSheaf : FLB (X := fun e => PSpace (R ⧸ I ^ (e + 1)) N) (projTrans I N) :=
  FLB.ofPull (fun e => baseChange N (Ideal.Quotient.mk (I ^ (e + 1)))) (projTrans_comp I N) (O1 R N) (O1_isLB R N)
end Projective
end GlobalTheory.FormalPic


