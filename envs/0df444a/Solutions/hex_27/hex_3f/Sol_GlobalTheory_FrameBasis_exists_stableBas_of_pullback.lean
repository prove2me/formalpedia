-- Prove2me | solution 1 for GlobalTheory.FrameBasis.exists_stableBas_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:46.225605+00:00
-- url     : https://prove2.me/submissions/b152d234-4e9a-4c32-b771-9a065461fcd2

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_86.hex_a7.Thm_GlobalTheory_FrameBasis_gs_pull_apply
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_FrameBasis_exists_total
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_GeomPointSections_PullRel_unique_left
import Theorems.hex_ad.hex_bc.Thm_GlobalTheory_GeomPointSections_exists_secEquiv
import Theorems.hex_27.hex_72.Thm_GlobalTheory_GeomPointSections_pw_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} {g : A'.left ⟶ A.left}
variable [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {w : LB.Iso L' (L.pull g)} {a : ℤ}
namespace GlobalTheory.FrameBasis
theorem _root_.solution (hg : IsPullback g A'.hom A.hom f) (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
    {T₀ : Over S'} {κ : Type} (e : κ → SecM A' L' a T₀) (he : StableBas e) :
    ∃ e' : κ → SecM A L a (Over.mk (T₀.hom ≫ f)), StableBas e' := by
  obtain ⟨h₀, _, f₀, s₀⟩ := exists_total hg (Over.mk (T₀.hom ≫ f)) T₀ (𝟙 _) (Category.id_comp _).symm
  rw [Category.comp_id] at f₀
  obtain ⟨E₀, -, R₀⟩ := exists_secEquiv hw hL hL' (IsIso.inv_hom_id h₀) (IsIso.hom_inv_id h₀) s₀.symm (fun c => c)
    (fun c => congrArg (fun q => q.appTop.hom c) f₀) a
  refine ⟨fun i => E₀ (e i), fun T _ u => ?_⟩
  let T' : Over S' := Over.mk (Y := T.left) (u.left ≫ T₀.hom)
  let u' : T' ⟶ T₀ := Over.homMk u.left rfl
  obtain ⟨h, _, f₁, s₁⟩ := exists_total hg T T' (𝟙 _)
    ((Category.assoc _ _ _).trans ((Over.w u).trans (Category.id_comp _).symm))
  rw [Category.comp_id] at f₁
  obtain ⟨E, hE, R⟩ := exists_secEquiv hw hL hL' (IsIso.inv_hom_id h) (IsIso.hom_inv_id h) s₁.symm (fun c => c)
    (fun c => congrArg (fun q => q.appTop.hom c) f₁) a
  have nat : h ≫ (u ▷ A).left = (u' ▷ A').left ≫ h₀ := by
    apply pullback.hom_ext
    · change (h ≫ (u ▷ A).left) ≫ (fst _ A).left = ((u' ▷ A').left ≫ h₀) ≫ (fst (Over.mk (T₀.hom ≫ f)) A).left
      rw [Category.assoc, whisker_fst_left, ← Category.assoc, f₁, Category.assoc, f₀, whisker_fst_left]
      rfl
    · change (h ≫ (u ▷ A).left) ≫ (snd _ A).left = ((u' ▷ A').left ≫ h₀) ≫ (snd (Over.mk (T₀.hom ≫ f)) A).left
      rw [Category.assoc, whisker_snd_left, s₁, Category.assoc, s₀, ← Category.assoc, whisker_snd_left]
  have comm : ∀ x, E (pull A' L' a u' x) = pull A L a u (E₀ x) := fun x => by
    refine Subtype.ext ((R _).unique_left hL' (IsIso.inv_hom_id h) fun Z r z p q hp hq => ?_)
    rw [gs_pull_apply u _ (r ≫ h) z p hp, gs_pull_apply u' _ r z q hq, Category.assoc, nat, ← Category.assoc,
      R₀ x Z (r ≫ (u' ▷ A').left) z p q ?_ (chart_le A' L' a u' q hq), ← pw_comp]
    · simp only [whisker_snd_left]
    · exact (congrArg (fun φ => φ (r z) ∈ LB.wchart L (fun _ : Fin 1 => (snd (Over.mk (T₀.hom ≫ f)) A).left) p)
        nat).mp (chart_le A L a u p hp)
  have : IsAffine T'.left := ‹IsAffine T.left›
  let E' : SecM A' L' a T' ≃ₗ[Γ(T.left, ⊤)] SecM A L a T := { E with map_smul' := hE }
  obtain ⟨b₁, b₂⟩ := he T' u'
  have e₁ : (fun i => pull A L a u (E₀ (e i))) = E'.toLinearMap ∘ fun i => pull A' L' a u' (e i) :=
    funext fun i => (comm _).symm
  rw [e₁]
  refine ⟨b₁.map' _ E'.ker, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span]
  exact (congrArg (Submodule.map E'.toLinearMap) b₂).trans ((Submodule.map_top _).trans E'.range)
end GlobalTheory.FrameBasis
