-- Prove2me | Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PullCochMemCoboundaries
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PullCochMemCoboundaries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:14:07.822395+00:00
-- url     : https://prove2.me/theorems/5d26b60a-2f37-5f4b-99e2-a8f52211dc2e
-- title:
--   Pull Coch Mem Coboundaries
-- statement:
--   Definitions and structural lemmas for Pull Coch Mem Coboundaries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CechDifferentialPullback/PullCochMemCoboundaries.lean

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_HodgeCoh_totH_succ
import Theorems.hex_e9.hex_74.Thm_GlobalTheory_HodgeCoh_totH_zero
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_HodgeCoh_totV_zero
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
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
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_51.hex_36.Thm_GroundTheory_Arith_SchemeCoh_d_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.HodgeCoh.totH_succ
attribute [local simp] GlobalTheory.HodgeCoh.totH_zero
attribute [local simp] GlobalTheory.HodgeCoh.totV_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
namespace CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh
section Ref
variable {X Y : TopCat.{0}} (f : X ⟶ Y) {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
  {Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : P ⟶ (Opens.map f).op ⋙ Q)
  {κ ι : Type} (V : κ → Opens Y) (U : ι → Opens X) (τ : ι → κ)
  (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i)))
include hτ in

theorem inter_le_map {n : ℕ} (t : Fin n → ι) : inter U t ≤ (Opens.map f).obj (inter V (τ ∘ t)) := by
  intro x hx
  rw [mem_inter_iff] at hx
  change f x ∈ inter V (τ ∘ t)
  rw [mem_inter_iff]
  exact fun a => hτ (t a) (hx a)
def pullCoch (n : ℕ) : Cochain P V n →+ Cochain Q U n where
  toFun σ t := res Q (inter_le_map f V U τ hτ t) (φ.app (op (inter V (τ ∘ t))) (σ (τ ∘ t)))
  map_zero' := by funext t; simp
  map_add' σ σ' := by funext t; simp
omit hτ in
theorem app_res_map {A B : Opens Y} (h : A ≤ B) (x : P.obj (op B)) :
    φ.app (op A) (res P h x) = res Q ((Opens.map f).monotone h) (φ.app (op B) x) := by
  simp only [res, ← ConcreteCategory.comp_apply, φ.naturality]
  rfl
theorem pullCoch_d (n : ℕ) (σ : Cochain P V n) :
    pullCoch f φ V U τ hτ (n + 1) (d P V n σ) = d Q U n (pullCoch f φ V U τ hτ n σ) := by
  funext t
  simp only [pullCoch, AddMonoidHom.coe_mk, ZeroHom.coe_mk, d_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [app_res_map, res_res, res_res]
  rfl
theorem pullCoch_mem_cocycles {n : ℕ} {σ : Cochain P V n} (hσ : σ ∈ cocycles P V n) :
    pullCoch f φ V U τ hτ n σ ∈ cocycles Q U n := by
  rw [mem_cocycles] at hσ ⊢
  rw [← pullCoch_d, hσ, map_zero]
theorem pullCoch_mem_coboundaries {n : ℕ} {σ : Cochain P V n} (hσ : σ ∈ coboundaries P V n) :
    pullCoch f φ V U τ hτ n σ ∈ coboundaries Q U n := by
  cases n with
  | zero =>
    rw [coboundaries_zero, AddSubgroup.mem_bot] at hσ ⊢
    rw [hσ, map_zero]
  | succ n =>
    rw [coboundaries_succ] at hσ ⊢
    obtain ⟨ρ, rfl⟩ := hσ
    exact ⟨pullCoch f φ V U τ hτ n ρ, (pullCoch_d f φ V U τ hτ n ρ).symm⟩
def cechPullH (n : ℕ) : cechH P V n →+ cechH Q U n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.codRestrict ((pullCoch f φ V U τ hτ n).comp (cocycles P V n).subtype)
    (cocycles Q U n) fun σ => pullCoch_mem_cocycles f φ V U τ hτ σ.2) fun σ hσ => by
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      exact pullCoch_mem_coboundaries f φ V U τ hτ (AddSubgroup.mem_addSubgroupOf.1 hσ)
end Ref
section Pull
open GlobalTheory.SheafPull
variable {X Y : TopCat.{0}} (f : X ⟶ Y) {G : AbSheaf Y} {G' : AbSheaf X}
def hPull (φ : G ⟶ (push f).obj G') (n : ℕ) : Sheaf.H.{0} G n →+ Sheaf.H.{0} G' n :=
  (GlobalTheory.SiteCoh.terminalEquiv G' n isTerminalTop).toAddMonoidHom.comp
    ((pull.{0, 0} f φ n (homOfLE le_top : (⊤ : Opens X) ⟶ (Opens.map f).obj ⊤)).comp
      (GlobalTheory.SiteCoh.terminalEquiv G n isTerminalTop).symm.toAddMonoidHom)
end Pull
section Forms
variable {K : Type} [Field K] {X Y : Scheme.{0}}
def CO (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (a j : ℕ) : Type :=
  cechH (X := X.toTopCat) (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj U j
instance (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (a j : ℕ) :
    AddCommGroup (CO q U a j) :=
  inferInstanceAs (AddCommGroup (cechH (X := X.toTopCat) (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj U j))
instance (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (a j : ℕ) :
    Module K (CO q U a j) :=
  letI := GlobalTheory.HodgeCoh.algΓ q
  inferInstanceAs (Module K (cechH (X := X.toTopCat) (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj U j))
def cechPull {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} {u : X ⟶ Y} (hu : u ≫ p = q)
    {κ ι : Type} (V : κ → Y.Opens) (U : ι → X.Opens) (τ : ι → κ) (hτ : ∀ i, U i ≤ u ⁻¹ᵁ V (τ i)) (a j : ℕ) :
    CO p V a j →+ CO q U a j :=
  cechPullH u.base (GlobalTheory.toAbSheafPush (GlobalTheory.HodgeCoh.omegaPull hu a)).hom V U τ hτ j
def cechOmAdd (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a))) (a j : ℕ) :
    CO q U a j ≃+ HodgeC q a j :=
  (cechHAddEquivH.{0} U hU hUaff (GlobalTheory.HodgeCoh.Omega q a) j).trans (GlobalTheory.coh.toH (GlobalTheory.HodgeCoh.Omega q a) j).symm
end Forms
end CrystallineSemistableComparison.Om.Cech


