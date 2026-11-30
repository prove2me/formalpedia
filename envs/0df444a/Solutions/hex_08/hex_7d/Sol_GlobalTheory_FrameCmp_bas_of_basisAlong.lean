-- Prove2me | solution 1 for GlobalTheory.FrameCmp.bas_of_basisAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:36:49.003563+00:00
-- url     : https://prove2.me/submissions/a36ecff0-38e8-47c6-8d20-6a950b688aa2

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_85.hex_a5.Thm_GlobalTheory_FrameCmp_ev_eq_gs
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_0b.hex_22.Thm_GlobalTheory_FrameCmp_exists_up_sec
import Theorems.hex_e1.hex_82.Thm_GlobalTheory_FrameCmp_ev_cv
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_98.hex_10.Thm_P2M_GlobalTheory_FrameCmp_whisker_snd__b1621618a75f
import Theorems.hex_78.hex_17.Thm_GlobalTheory_FrameCmp_lin_univ
import Theorems.hex_72.hex_19.Thm_GlobalTheory_FrameCmp_comes_of_isVal
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_LN_Frames_snd_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
open MonoidalCategory CartesianMonoidalCategory ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
variable {Z Z₁ : Scheme.{0}}
variable {G : Over Z} {G₁ : Over Z₁} {L : LB G.left} {L₁ : LB G₁.left} {f : Z ⟶ Z₁} {φ : G.left ⟶ G₁.left}
  (w : LB.Iso L (L₁.pull φ)) {N n : ℕ}
variable {w} (hφ : IsPullback φ G.hom G₁.hom f) (hw : PGen w) (hL : L.IsLB) (hL₁ : L₁.IsLB)
include hφ hw hL hL₁
namespace GlobalTheory.FrameCmp
theorem _root_.solution {T : Over Z₁} {b : Fin n → LB.Sec (LPow G₁ L₁ (N : ℤ) T)} {v : Fin n → (probes G L).F}
    (hv : ∀ i, IsVal w (b i) (v i)) {W : Type} [CommRing W] (χ : Sp W ⟶ Z) {χ' : Sp W ⟶ Z₁} (hχ : χ' = χ ≫ f)
    (h : Over.mk χ' ⟶ T) (hb : BasisAlong G₁ L₁ N h b) : Bas N χ v := by
  have hs : (snd (Over.mk χ') G₁).left ≫ G₁.hom = ((fst (Over.mk χ') G₁).left ≫ χ) ≫ f := by
    rw [Category.assoc, ← hχ]; exact Frames.snd_hom G₁ (Over.mk χ')
  obtain ⟨ψ, ψ₁, ψ₂⟩ : ∃ ψ : (Over.mk χ' ⊗ G₁).left ⟶ G.left, ψ ≫ φ = (snd (Over.mk χ') G₁).left ∧
      ψ ≫ G.hom = (fst (Over.mk χ') G₁).left ≫ χ := ⟨hφ.lift _ _ hs, hφ.lift_fst _ _ _, hφ.lift_snd _ _ _⟩
  refine ⟨fun c hc => ?_, fun i => comes_of_isVal hφ hw hL hL₁ (hv i) χ h.left ((Over.w h).trans hχ), fun v' hv' => ?_⟩
  · let o : LB.Sec (LPow G₁ L₁ (N : ℤ) (Over.mk χ')) := ⟨fun _ => 0, fun _ _ => by rw [map_zero, map_zero, mul_zero]⟩
    have ho : ∀ z J, Good L₁ z J → sval (L := L₁) (φ := fun _ : Fin 1 => (snd (Over.mk χ') G₁).left)
        (ε := fun _ => (N : ℤ)) o (𝟙 _) z J = 0 := fun z J hJ =>
      (gs_eq _ _ _ (hJ.mem (fun _ : Fin 1 => (snd (Over.mk χ') G₁).left) (𝟙 _)) _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))
    have H₀ : Lin G₁ L₁ N h b 0 o := fun z J hJ => (ho z J hJ).trans (Finset.sum_eq_zero fun i _ => by
      rw [Pi.zero_apply, gs_eq _ _ ⊤ trivial, map_zero, map_zero, zero_mul]).symm
    have H₁ : Lin G₁ L₁ N h b (fun i => (Scheme.ΓSpecIso (CommRingCat.of W)).inv.hom (c i)) o := fun z J hJ => by
      obtain ⟨k, hk⟩ := exists_chart hL (ψ z)
      have e : (h ▷ G₁).left ≫ (snd T G₁).left = ψ ≫ φ := (whisker_snd' G₁ h).trans ψ₁.symm
      have hj : φ (ψ z) ∈ L₁.U (J ((h ▷ G₁).left ≫ (snd T G₁).left)) :=
        (congrArg (fun q => q z ∈ L₁.U (J ((h ▷ G₁).left ≫ (snd T G₁).left))) e).mp (hJ _)
      have E := congrArg ((gw w ψ z (J ((h ▷ G₁).left ≫ (snd T G₁).left)) k ^ (N : ℤ)).val * ·)
        (hc (⟨_, ψ, z, k, hk⟩ : Pt G L) (fst (Over.mk χ') G₁).left ψ₂.symm)
      refine (ho z J hJ).trans ((mul_zero _).symm.trans (E.symm.trans ((Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).trans (congrArg₂ (· * ·) (ev_eq_gs _ _ _)
          (hv i (⟨_, ψ, z, k, hk⟩ : Pt G L) (h ▷ G₁).left _ e hj).symm)))))
    have E := (hb o).unique H₁ H₀
    exact funext fun i => (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of W)).inv).1
      ((congrFun E i).trans (map_zero _).symm)
  · obtain ⟨a, ha⟩ := hv' _ ψ (fst (Over.mk χ') G₁).left ψ₂.symm
    obtain ⟨t, ht⟩ := exists_up_sec hw hL₁ hL (φ := fun _ : Fin 1 => (snd (Over.mk χ') G₁).left) (fun _ => ψ₁) a
    obtain ⟨c, hc, -⟩ := hb t
    refine ⟨fun i => cv (R := W) (𝟙 (Sp W)) (c i), fun p τ e => ?_⟩
    obtain ⟨r, r₁, r₂⟩ := exists_lift G₁ (Over.mk χ') τ (p.g ≫ φ) (by
      show τ ≫ χ' = _
      rw [hχ, ← Category.assoc, e, Category.assoc, Category.assoc, hφ.w])
    have hr : r ≫ ψ = p.g := hφ.hom_ext (by rw [Category.assoc, ψ₁, r₂])
      (by rw [Category.assoc, ψ₂, ← Category.assoc, r₁, e])
    obtain ⟨j, hj⟩ := exists_chart hL₁ (φ (p.g p.y))
    have hj' : (snd (Over.mk χ') G₁).left (r p.y) ∈ L₁.U j := (congrArg (fun q => q p.y ∈ L₁.U j) r₂).mpr hj
    have E := ht _ r p.y (fun _ => j) (fun _ => p.k) (Set.mem_iInter.2 fun _ => hj')
      (Set.mem_iInter.2 fun _ => (congrArg (fun q => q p.y ∈ L.U p.k) hr).mpr p.hk)
    rw [ha p r hr, pw, Fin.prod_univ_one, hr] at E
    refine (Units.mul_right_inj (gw w p.g p.y j p.k ^ (N : ℤ))).1 (E.symm.trans ((lin_univ hL₁ hc r p.y j hj').trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans (Finset.mul_sum _ _ _).symm)))
    rw [hv i p _ j (by rw [Category.assoc, whisker_snd', r₂]) hj, r₁, ev_cv, Category.comp_id, mul_left_comm]
end GlobalTheory.FrameCmp
