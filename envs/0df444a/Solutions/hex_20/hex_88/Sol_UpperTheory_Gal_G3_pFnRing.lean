-- Prove2me | solution 1 for UpperTheory.Gal.G3.pFnRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:26.670036+00:00
-- url     : https://prove2.me/submissions/1cd710d5-c6db-44cd-9985-58626675a3bf

import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_0c.hex_64.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFnRing
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3
namespace UpperTheory.Gal.G3.FunctionRings
variable {G R : Type} [Group G] [Field R] {K : Subgroup G}
variable {B : Scheme.{0}} (X : Tower B G)
end UpperTheory.Gal.G3.FunctionRings
private theorem apply_out_mk_eq_of_tower_biinvariant {B : Scheme} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R]
    (j : X.ι) (f : G → R) (hf : ∀ k ∈ X.K j, ∀ g : G, f (k * g) = f g ∧ f (g * k) = f g) (w : G) :
    f ((QuotientGroup.mk w : G ⧸ X.K j).out) = f w := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (X.K j) w
  rw [hu]
  exact (hf _ u.2 w).2
private theorem tower_isFn_ind_inv_of_mem {B : Scheme} {G : Type} [Group G] (X : Tower B G) (R : Type) [Field R]
    (j : X.ι) (h : G) (hh : h ∈ X.Δ) : X.IsFn j (ind R (X.K j) h⁻¹) := by
  classical
  have key : ∀ g, ind R (X.K j) h⁻¹ g ≠ 0 ↔
      g ∈ DoubleCoset.doubleCoset h⁻¹ (X.K j : Set G) (X.K j) := by
    intro g
    unfold ind
    rw [Set.indicator_apply]
    split_ifs with hg <;> simp [hg]
  have memL : ∀ k ∈ X.K j, ∀ g, k * g ∈ DoubleCoset.doubleCoset h⁻¹ (X.K j : Set G) (X.K j) ↔
      g ∈ DoubleCoset.doubleCoset h⁻¹ (X.K j : Set G) (X.K j) := by
    intro k hk g
    simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      refine ⟨k⁻¹ * x, (X.K j).mul_mem ((X.K j).inv_mem hk) hx, y, hy, ?_⟩
      rw [show k⁻¹ * x * h⁻¹ * y = k⁻¹ * (x * h⁻¹ * y) by group, ← e]
      group
    · rintro ⟨x, hx, y, hy, e⟩
      exact ⟨k * x, (X.K j).mul_mem hk hx, y, hy, by rw [e]; group⟩
  have memR : ∀ k ∈ X.K j, ∀ g, g * k ∈ DoubleCoset.doubleCoset h⁻¹ (X.K j : Set G) (X.K j) ↔
      g ∈ DoubleCoset.doubleCoset h⁻¹ (X.K j : Set G) (X.K j) := by
    intro k hk g
    simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      refine ⟨x, hx, y * k⁻¹, (X.K j).mul_mem hy ((X.K j).inv_mem hk), ?_⟩
      rw [show x * h⁻¹ * (y * k⁻¹) = (x * h⁻¹ * y) * k⁻¹ by group, ← e]
      group
    · rintro ⟨x, hx, y, hy, e⟩
      exact ⟨x, hx, y * k, (X.K j).mul_mem hy hk, by rw [e]; group⟩
  refine ⟨fun k hk g => ⟨?_, ?_⟩, fun g hg => ?_, ?_⟩
  · unfold ind
    simp only [Set.indicator_apply, memL k hk g, Pi.one_apply]
  · unfold ind
    simp only [Set.indicator_apply, memR k hk g, Pi.one_apply]
  · obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp ((key g).mp hg)
    rw [e, show (x * h⁻¹ * y)⁻¹ = y⁻¹ * (h * x⁻¹) by group]
    exact X.Δ.mul_mem (X.K_le _ _ ((X.K j).inv_mem hy))
      (X.Δ.mul_mem hh (X.K_le _ _ ((X.K j).inv_mem hx)))
  · obtain ⟨m, -, -, hS⟩ := X.deep j {(j, h)}
    have hu : ∀ u ∈ X.K m, h * u * h⁻¹ ∈ X.K j :=
      fun u hu => hS (j, h) (Finset.mem_singleton_self _) u hu
    have fin : Finite (X.K j ⧸ (X.K m).subgroupOf (X.K j)) := by
      have := X.idx m j
      rw [Subgroup.relIndex, Subgroup.index] at this
      exact (Nat.card_ne_zero.mp this).2
    refine (Set.finite_range (fun q : X.K j ⧸ (X.K m).subgroupOf (X.K j) =>
      (QuotientGroup.mk (((q.out : X.K j) : G) * h⁻¹) : G ⧸ X.K j))).subset ?_
    intro y hy
    obtain ⟨x, hx, z, hz, e⟩ := DoubleCoset.mem_doubleCoset.mp ((key _).mp hy)
    refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_⟩
    obtain ⟨u, hu'⟩ := QuotientGroup.mk_out_eq_mul ((X.K m).subgroupOf (X.K j)) ⟨x, hx⟩
    have hum : ((u : X.K j) : G) ∈ X.K m := Subgroup.mem_subgroupOf.mp u.2
    have hc := hu _ hum
    simp only
    rw [hu']
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    rw [e, QuotientGroup.eq]
    rw [show ((⟨x, hx⟩ * (u : X.K j) : X.K j) : G) = x * ((u : X.K j) : G) from rfl]
    rw [show (x * ((u : X.K j) : G) * h⁻¹)⁻¹ * (x * h⁻¹ * z) =
      (h * ((u : X.K j) : G) * h⁻¹)⁻¹ * z by group]
    exact (X.K j).mul_mem ((X.K j).inv_mem hc) hz
private theorem tower_isFn_add {B : Scheme} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R]
    (j : X.ι) (f f' : G → R) (hf : X.IsFn j f) (hf' : X.IsFn j f') : X.IsFn j (f + f') := by
  obtain ⟨a1, b1, c1⟩ := hf
  obtain ⟨a2, b2, c2⟩ := hf'
  refine ⟨fun k hk g => ?_, fun g hg => ?_, (c1.union c2).subset ?_⟩
  · simp [(a1 k hk g).1, (a1 k hk g).2, (a2 k hk g).1, (a2 k hk g).2]
  · by_cases h1 : f g = 0
    · exact b2 g (by simpa [h1] using hg)
    · exact b1 g h1
  · intro y hy
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    exact hy (by simp [hn.1, hn.2])
private theorem tower_isFn_conv {B : Scheme} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R]
    (j : X.ι) (f f' : G → R) (hf : X.IsFn j f) (hf' : X.IsFn j f') :
    X.IsFn j (conv (X.K j) f f') := by
  obtain ⟨a1, b1, c1⟩ := hf
  obtain ⟨a2, b2, c2⟩ := hf'
  have nz : ∀ x, conv (X.K j) f f' x ≠ 0 →
      ∃ y : G ⧸ X.K j, f y.out ≠ 0 ∧ f' (y.out⁻¹ * x) ≠ 0 := by
    intro x hx
    by_contra hn
    push_neg at hn
    apply hx
    have h0 : ∀ y : G ⧸ X.K j, f y.out * f' (y.out⁻¹ * x) = 0 := by
      intro y
      by_cases h : f y.out = 0
      · simp [h]
      · simp [hn y h]
    simp only [conv, h0, finsum_zero]
  refine ⟨fun k hk g => ⟨?_, ?_⟩, fun g hg => ?_, ?_⟩
  · unfold conv
    rw [← finsum_comp_equiv (MulAction.toPerm k : Equiv.Perm (G ⧸ X.K j))]
    refine finsum_congr (fun z => ?_)
    have e1 : (MulAction.toPerm k : Equiv.Perm (G ⧸ X.K j)) z =
        (QuotientGroup.mk (k * z.out) : G ⧸ X.K j) := by
      conv_lhs => rw [← QuotientGroup.out_eq' z]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (X.K j) (k * z.out)
    rw [e1, hu, (a1 _ u.2 _).2, (a1 k hk _).1]
    congr 1
    rw [show (k * z.out * (u : G))⁻¹ * (k * g) = (u : G)⁻¹ * (z.out⁻¹ * g) by group]
    exact (a2 _ ((X.K j).inv_mem u.2) _).1
  · unfold conv
    refine finsum_congr (fun y => ?_)
    rw [← mul_assoc, (a2 k hk _).2]
  · obtain ⟨y, h1, h2⟩ := nz g hg
    have := X.Δ.mul_mem (b2 _ h2) (b1 _ h1)
    rwa [show (y.out⁻¹ * g)⁻¹ * y.out⁻¹ = g⁻¹ by group] at this
  · refine (Set.Finite.biUnion (t := fun y : G ⧸ X.K j =>
      (fun w => (y.out : G) • w) '' {z : G ⧸ X.K j | f' z.out ≠ 0}) c1
      (fun y _ => c2.image _)).subset ?_
    intro x hx
    obtain ⟨y, h1, h2⟩ := nz _ hx
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    refine ⟨y, h1, QuotientGroup.mk (y.out⁻¹ * x.out), ?_, ?_⟩
    · rw [apply_out_mk_eq_of_tower_biinvariant X j f' a2]
      exact h2
    · rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left, QuotientGroup.out_eq']
private theorem tower_isFn_smul {B : Scheme} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R]
    (j : X.ι) (c : R) (f : G → R) (hf : X.IsFn j f) : X.IsFn j (c • f) := by
  obtain ⟨a1, b1, c1⟩ := hf
  refine ⟨fun k hk g => ?_, fun g hg => b1 g ?_, c1.subset ?_⟩
  · simp [(a1 k hk g).1, (a1 k hk g).2]
  · intro h0
    apply hg
    simp [h0]
  · intro y hy h0
    apply hy
    simp [h0]
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3
open UpperTheory.Gal.G3.FunctionRings
namespace UpperTheory.Gal.G3
theorem _root_.solution : FnRing := by
  intro B G _ X R _ j
  refine ⟨fun h hh => tower_isFn_ind_inv_of_mem X R j h hh, ?_,
    fun f f' hf hf' => ⟨tower_isFn_add X j f f' hf hf', tower_isFn_conv X j f f' hf hf'⟩,
    fun c f hf => tower_isFn_smul X j c f hf⟩
  refine ⟨fun k _ g => ⟨rfl, rfl⟩, fun g hg => (hg rfl).elim, ?_⟩
  simp
end UpperTheory.Gal.G3
