-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.isGenSec_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:32.048433+00:00
-- url     : https://prove2.me/submissions/870d0f4c-aa22-4218-ab95-28d06b0fcf09

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_b9.hex_0d.Thm_GlobalTheory_ThetaInValues_exists_powerSection_of_chartFunctions
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3e.hex_5e.Thm_GlobalTheory_FlatSec_exists_comb_of_flat
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
namespace GlobalTheory.ThetaInValues
theorem _root_.solution {R F : Type} [CommRing R] [CommRing F] (g : R →+* F) (hg : g.Flat) (P : PolAV (Sp R))
    (th : H0 P.L 1) (hth : ∀ s : H0 P.L 1, ∃ r : R, ∀ j, s.f j = resTop _ (scal P.A.hom r) * th.f j)
    (q : Sp F ⟶ Sp R) (hq : q = Spec.map (CommRingCat.ofHom g)) :
    ∃ th' : LB.Sec (LPow P.A P.L 1 (Over.mk q)), IsGenSec P.A P.L 1 th' ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk q ⊗ P.A).left) (z : Z) (J), Good P.L z J →
        sval (φ := fun _ : Fin 1 => (snd (Over.mk q) P.A).left) (ε := fun _ => 1) th' r z J =
          sval th (r ≫ (snd (Over.mk q) P.A).left) z J := by
  subst hq
  set T : Over (Sp R) := Over.mk (Spec.map (CommRingCat.ofHom g)) with hT
  have hL := P.isLB
  have := P.isAb.proper
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  have : QuasiSeparatedSpace P.A.left := quasiSeparatedSpace_of_quasiSeparated P.A.hom
  let th' : LB.Sec (LPow P.A P.L 1 T) := VVRank.pullTo (φ' := fun _ : Fin 1 => (snd T P.A).left) th (snd T P.A).left
    (fun _ => Category.comp_id _)
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ P.A).left) (z : Z) (J), Good P.L z J →
      sval (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => 1) th' r z J =
        sval th (r ≫ (snd T P.A).left) z J := fun Z r z J hJ => VVRank.sval_pullTo _ _ _ r z hJ
  refine ⟨th', fun s => ?_, hv⟩
  obtain ⟨σ, hσ⟩ := exists_sec hL (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => 1)
    (φ' := fun _ : PUnit => (snd T P.A).left) (ε' := fun _ => 1) (fun U _ h => by simp) s
  obtain ⟨n, c, u, hu⟩ := FlatSec.exists_comb_of_flat R F g hg P.A.left P.A.hom (T ⊗ P.A).left (snd T P.A).left
    (fst T P.A).left (IsPullback.of_hasPullback T.hom P.A.hom).flip P.L hL σ
  choose u' hu' using fun i => exists_powerSection_of_chartFunctions (u i)
  choose r hr using fun i => hth (u' i)
  have key : SecM.ofSec P.A s = (show Γ(T.left, ⊤) from (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
      (∑ i, c i * g (r i))) • SecM.ofSec P.A th' := ThetaAct.sv_ext hL fun y J hJ => by
    let κ : F →+* (T ⊗ P.A).left.presheaf.stalk y := (((T ⊗ P.A).left.presheaf.germ ⊤ y trivial).hom.comp
      (fst T P.A).left.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
    have k₁ : ∀ a, gs (fst T P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom a) = κ a :=
      fun a => gs_eq _ y ⊤ trivial _
    have k₂ : ∀ a, gs (𝟙 _) y ⊤ (AbLaw.cst (fst T P.A).left ⊤ a) = κ a := fun a =>
      (gs_res (𝟙 _) y (V := ⊤) le_top trivial _).trans ((gs_pull (𝟙 _) (fst T P.A).left y ⊤ trivial _).trans
        (by rw [Category.id_comp]; exact k₁ a))
    have k₃ : ∀ a, gs (snd T P.A).left y ⊤ (scal P.A.hom a) = κ (g a) := fun a => by
      refine (gs_pull (snd T P.A).left P.A.hom y ⊤ trivial _).trans ?_
      rw [show (snd T P.A).left ≫ P.A.hom = (fst T P.A).left ≫ T.hom from (pullback.condition (f := T.hom) (g := P.A.hom)).symm, ← k₁]
      refine (gs_pull (fst T P.A).left T.hom y ⊤ trivial _).symm.trans (congrArg _ ?_)
      exact (congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))).symm
    have hk : (snd T P.A).left y ∈ P.L.U (J (snd T P.A).left) := hJ _
    have hm : (snd T P.A).left y ∈ LB.wchart P.L (fun _ : Fin 1 => 𝟙 P.A.left) (fun _ => J (snd T P.A).left) :=
      Set.mem_iInter.2 fun _ => hk
    rw [ThetaAct.sv_smul _ _ _ _ hJ, Category.id_comp]
    refine (hσ _ _ y J hJ).symm.trans ((hu y _ (hJ (𝟙 _ ≫ (snd T P.A).left))).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k₁ _) (hv _ _ y J hJ)).symm))
    rw [map_sum, Finset.sum_mul, Category.id_comp, sval_of th _ y J (fun _ => J (snd T P.A).left)
      (fun _ => by rw [Category.comp_id])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [k₂, map_mul, _root_.mul_assoc, ← hu' i _ _ y _ hk, ← k₃]
    exact congrArg _ (((congrArg (gs _ y _) (hr i _)).trans (gs_mul _ y _ hm _ _)).trans (congrArg (· * _) (gs_res _ y _ hm _)))
  exact ⟨_, fun j => congrArg (fun q => q.1 j) key⟩
end GlobalTheory.ThetaInValues
