-- Prove2me | solution 1 for GlobalTheory.SecDim.sectionsHaveFiniteDimension_iff_pull_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:30.765555+00:00
-- url     : https://prove2.me/submissions/10f03933-d2fc-4aaf-9db4-e500919a0a08

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_SecDim_resG_constHom
import Theorems.hex_e6.hex_99.Thm_GlobalTheory_SecDim_appLE_constFn
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_SecDim_sectionsHaveFiniteDimension_congr_addEquiv
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_chartSec_f
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
namespace GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
private theorem presheaf_map_homOfLE_map_homOfLE_apply {Z : Scheme.{0}} {U V W : Z.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (x : Γ(Z, U)) :
    (Z.presheaf.map (homOfLE h2).op).hom ((Z.presheaf.map (homOfLE h1).op).hom x) =
      (Z.presheaf.map (homOfLE (h2.trans h1)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl
private theorem presheaf_map_homOfLE_refl_apply {Z : Scheme.{0}} {U : Z.Opens} (h : U ≤ U) (x : Γ(Z, U)) :
    (Z.presheaf.map (homOfLE h).op).hom x = x := by
  rw [show (homOfLE h).op = 𝟙 (Opposite.op U) from rfl, CategoryTheory.Functor.map_id]
  rfl
private theorem exists_sec_addEquiv_pull_of_bijective_app (p : X ⟶ Sp K) (M : LB X) (φ : Y ⟶ X)
    (hφ : ∀ V, Function.Bijective (φ.app V).hom) :
    ∃ E : M.Sec ≃+ (M.pull φ).Sec, ∀ (a : K) (s : M.Sec), E (constHom p a • s) = constHom (φ ≫ p) a • E s := by
  have hle : ∀ j : M.ι, φ ⁻¹ᵁ M.U j ≤ (M.pull φ).U (fun _ => j) := fun j y hy => mem_pull.2 hy
  have hP : ∀ (s : M.Sec) (J : PUnit → M.ι),
      (secPull s φ).f J = (φ.appLE _ _ ((chartPullPull M φ).le J)).hom (s.f (J PUnit.unit)) :=
    fun s J => chartSec_f (chartPullPull M φ) s J
  let P : M.Sec →+ (M.pull φ).Sec :=
    { toFun := fun s => secPull s φ
      map_zero' := DVR.SecOps.sec_ext fun (J : PUnit → M.ι) => (hP 0 J).trans (map_zero _)
      map_add' := fun s t => DVR.SecOps.sec_ext fun (J : PUnit → M.ι) => by
        show (secPull (s + t) φ).f J = (secPull s φ).f J + (secPull t φ).f J
        exact (hP (s + t) J).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (hP s J).symm (hP t J).symm)) }
  have inj : Function.Injective P := fun s t hst => DVR.SecOps.sec_ext fun j => by
    have h1 := congrArg (fun u : (M.pull φ).Sec => u.f (fun _ => j)) hst
    change (secPull s φ).f _ = (secPull t φ).f _ at h1
    rw [hP, hP] at h1
    apply (hφ (M.U j)).1
    have h2 := congrArg (Y.presheaf.map (homOfLE (hle j)).op).hom h1
    exact (presheaf_map_homOfLE_refl_apply _ _).symm.trans ((presheaf_map_homOfLE_map_homOfLE_apply _ _ _).symm.trans (h2.trans ((presheaf_map_homOfLE_map_homOfLE_apply _ _ _).trans (presheaf_map_homOfLE_refl_apply _ _))))
  have surj : Function.Surjective P := fun t => by
    let e := fun j : M.ι => Equiv.ofBijective _ (hφ (M.U j))
    have a1 : ∀ j x, (φ.app (M.U j)).hom ((e j).symm x) = x := fun j x => (e j).apply_symm_apply x
    let s : M.Sec :=
      { f := fun j => (e j).symm ((Y.presheaf.map (homOfLE (hle j)).op).hom (t.f (fun _ => j)))
        compat := fun i j => by
          apply (hφ (M.U i ⊓ M.U j)).1
          rw [map_mul]
          have n1 := DVR.app_rs φ (inf_le_left : M.U i ⊓ M.U j ≤ M.U i)
            ((e i).symm ((Y.presheaf.map (homOfLE (hle i)).op).hom (t.f (fun _ => i))))
          have n2 := DVR.app_rs φ (inf_le_right : M.U i ⊓ M.U j ≤ M.U j)
            ((e j).symm ((Y.presheaf.map (homOfLE (hle j)).op).hom (t.f (fun _ => j))))
          simp only [DVR.rs] at n1 n2
          rw [n1, n2, a1, a1, presheaf_map_homOfLE_map_homOfLE_apply, presheaf_map_homOfLE_map_homOfLE_apply]
          have hij : φ ⁻¹ᵁ (M.U i ⊓ M.U j) ≤ (M.pull φ).U (fun _ => i) ⊓ (M.pull φ).U (fun _ => j) :=
            le_inf (((TopologicalSpace.Opens.map φ.base).monotone inf_le_left).trans (hle i))
              (((TopologicalSpace.Opens.map φ.base).monotone inf_le_right).trans (hle j))
          have tc := congrArg (Y.presheaf.map (homOfLE hij).op).hom (t.compat (fun _ => i) (fun _ => j))
          rw [map_mul, presheaf_map_homOfLE_map_homOfLE_apply, presheaf_map_homOfLE_map_homOfLE_apply] at tc
          rw [tc]
          congr 1
          simp only [LB.pull, LB.LinComb, Fintype.prod_unique, zpow_one]
          unfold res pullU
          exact (presheaf_map_homOfLE_map_homOfLE_apply _ _ _).trans (presheaf_map_homOfLE_refl_apply _ _) }
    refine ⟨s, DVR.SecOps.sec_ext fun (J : PUnit → M.ι) => ?_⟩
    change (secPull s φ).f J = t.f J
    refine (hP s J).trans ?_
    change (Y.presheaf.map _).hom ((φ.app _).hom ((e (J PUnit.unit)).symm _)) = _
    rw [a1]
    exact (presheaf_map_homOfLE_map_homOfLE_apply _ _ _).trans (presheaf_map_homOfLE_refl_apply _ _)
  exact ⟨AddEquiv.ofBijective P ⟨inj, surj⟩, fun a s => DVR.SecOps.sec_ext fun (J : PUnit → M.ι) => by
    change (secPull (constHom p a • s) φ).f J = resG Y le_top (constHom (φ ≫ p) a) * (secPull s φ).f J
    refine (hP _ J).trans ?_
    refine Eq.trans ?_ (congrArg (resG Y le_top (constHom (φ ≫ p) a) * ·) (hP s J)).symm
    change (φ.appLE _ _ _).hom (resG X le_top (constHom p a) * s.f (J PUnit.unit)) = _
    refine (map_mul _ _ _).trans ?_
    congr 1
    exact (congrArg (φ.appLE _ _ _).hom (resG_constHom p _ a)).trans
      ((appLE_constFn p φ _ a).trans (resG_constHom (φ ≫ p) _ a).symm)⟩
end GlobalTheory.SecDim
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
namespace GlobalTheory.SecDim
theorem _root_.solution (p : X ⟶ Sp K) (M : LB X) (φ : Y ⟶ X) (hφ : ∀ V, Function.Bijective (φ.app V).hom)
    (r : ℕ) : SectionsHaveFiniteDimension p M r ↔ SectionsHaveFiniteDimension (φ ≫ p) (M.pull φ) r := by
  obtain ⟨E, hE⟩ := exists_sec_addEquiv_pull_of_bijective_app p M φ hφ
  exact sectionsHaveFiniteDimension_congr_addEquiv p (φ ≫ p) E hE r
end GlobalTheory.SecDim
