-- Prove2me | Definitions.hex_cc.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimPullTensorPull
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PrimPullTensorPull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:07.474557+00:00
-- url     : https://prove2.me/theorems/ccb38950-b4be-560d-9cc8-66ce84528dfa
-- title:
--   Prim Pull Tensor Pull
-- statement:
--   Definitions and structural lemmas for Prim Pull Tensor Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimPullTensorPull.lean

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_e7.hex_c5.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyOne_id
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_15.hex_40.Thm_GlobalTheory_Cris_IsMor_pullCohomologyOne_id
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_FlatQuotient_epi_of_flat_surjective
import Theorems.hex_57.hex_69.Thm_GlobalTheory_FlatQuotient_epi_tensorHom
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6f.hex_44.Thm_GlobalTheory_IwLevel_Chain_existsUnique_close
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_IwLevel_htAct_act
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SecAff_pull_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_93.hex_7c.Thm_P2M_GlobalTheory_IwLevel_Chain___lin_be960f735599
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IwLevel.htAct_act
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped NumberField TensorProduct
open GlobalTheory.Cris DividedPowers
attribute [local instance] Over.cartesianMonoidalCategory
universe u
namespace GlobalTheory.SSG
structure DRChain (C : Type) [CommRing C] (n : ℕ) : Type (u + 1) where

  M : Fin (n + 1) → Type u
  [acg : ∀ i, AddCommGroup (M i)]
  [mod : ∀ i, Module C (M i)]

  f : ∀ i : Fin n, M i.castSucc →ₗ[C] M i.succ

  g : M (Fin.last n) →ₗ[C] M 0

  ω : ∀ i, Submodule C (M i)
attribute [instance] DRChain.acg DRChain.mod
namespace DRChain
variable {C : Type} [CommRing C] {n : ℕ}
def comp (X : DRChain.{u} C n) : ∀ i : Fin (n + 1), X.M 0 →ₗ[C] X.M i :=
  Fin.induction LinearMap.id (fun i h ↦ X.f i ∘ₗ h)
@[simp] theorem comp_zero (X : DRChain.{u} C n) : X.comp 0 = LinearMap.id := rfl
@[simp] theorem comp_succ (X : DRChain.{u} C n) (i : Fin n) :
    X.comp i.succ = X.f i ∘ₗ X.comp i.castSucc := rfl
def ofLMPoint {ϖ : C} [NeZero n] (P : LMPoint C ϖ n) : DRChain.{0} C n where
  M _ := Fin n → C
  f i := stdStep ϖ i
  g := LinearMap.id
  ω i := P.ℓ ⟨(i : ℕ) % n, Nat.mod_lt _ (NeZero.pos n)⟩
end DRChain
end GlobalTheory.SSG
namespace GlobalTheory.DeRham
variable {C : Type} [CommRing C] {O : Type} [Ring O]
  {B B' B'' : Over (Sp C)} [GrpObj B] [GrpObj B'] [GrpObj B'']
theorem primPull_comp (f : B ⟶ B') (g : B' ⟶ B'') [IsMonHom f] [IsMonHom g] :
    primPull (dp0 C) (𝟙 _) (f ≫ g) = primPull (dp0 C) (𝟙 _) f ∘ₗ primPull (dp0 C) (𝟙 _) g :=
  LinearMap.ext fun c ↦ (GrpMor.pull_pull (homMor (dp0 C) (𝟙 _) g) (homMor (dp0 C) (𝟙 _) f)
    (homMor (dp0 C) (𝟙 _) (f ≫ g)) (fun _ ↦ rfl) rfl c).symm
theorem primPull_congr {f g : B ⟶ B'} [IsMonHom f] [IsMonHom g] (e : f = g) :
    primPull (dp0 C) (𝟙 _) f = primPull (dp0 C) (𝟙 _) g := by
  subst e; rfl
theorem primPull_mul (f g : B ⟶ B') [IsMonHom f] [IsMonHom g] [IsMonHom (f * g)] :
    primPull (dp0 C) (𝟙 _) (f * g) = primPull (dp0 C) (𝟙 _) f + primPull (dp0 C) (𝟙 _) g :=
  LinearMap.ext fun c ↦ Subtype.ext (c.2 B f g)
theorem primPull_id : primPull (dp0 C) (𝟙 _) (𝟙 B) = LinearMap.id :=
  LinearMap.ext fun c ↦ Subtype.ext (IsMor.pullCohomologyOne_id _ c.1)
variable [IsCommMonObj B] [IsCommMonObj B'] [IsCommMonObj B'']
def opPull (ρ : RingAct B O) (x : O) : Module.End C (primDR B) :=
  haveI := ρ.hom x
  primPull (dp0 C) (𝟙 _) (ρ.act x)
theorem opPull_add (ρ : RingAct B O) (x y : O) : opPull ρ (x + y) = opPull ρ x + opPull ρ y := by
  haveI := ρ.hom
  have e : ρ.act (x + y) = ρ.act x * ρ.act y := ρ.map_add x y
  haveI : IsMonHom (ρ.act x * ρ.act y) := e ▸ ρ.hom _
  exact (primPull_congr e).trans (primPull_mul _ _)
theorem opPull_one (ρ : RingAct B O) : opPull ρ 1 = 1 := by
  haveI := ρ.hom
  exact (primPull_congr ρ.map_one).trans primPull_id
def opPullHom (ρ : RingAct B O) : O →+ Module.End C (primDR B) :=
  AddMonoidHom.mk' (opPull ρ) (opPull_add ρ)
def tensorPull (ρ : RingAct B O) : C ⊗[ℤ] O →ₗ[ℤ] Module.End C (primDR B) :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (c : C) (x : O) ↦ c • opPull ρ x)
    (fun c c' x ↦ add_smul c c' _)
    (fun k c x ↦ smul_assoc k c _)
    (fun c x y ↦ by rw [opPull_add, smul_add])
    (fun k c x ↦ by
      change c • opPullHom ρ (k • x) = k • (c • opPullHom ρ x)
      rw [map_zsmul, smul_comm]))
@[simp] theorem tensorPull_tmul (ρ : RingAct B O) (c : C) (x : O) :
    tensorPull ρ (c ⊗ₜ x) = c • opPull ρ x := rfl
def eigSub (ρ : RingAct B O) {K : Type} [CommRing K] [Algebra K O] (χ : K →+* C) :
    Submodule C (primDR B) :=
  ⨅ x : K, LinearMap.ker (opPull ρ (algebraMap K O x) - χ x • (1 : Module.End C (primDR B)))
theorem mem_eigSub {ρ : RingAct B O} {K : Type} [CommRing K] [Algebra K O] {χ : K →+* C}
    {h : primDR B} : h ∈ eigSub ρ χ ↔ ∀ x, opPull ρ (algebraMap K O x) h = χ x • h := by
  simp [eigSub, Submodule.mem_iInf, sub_eq_zero]
def epsPart (ρ : RingAct B O) {K : Type} [CommRing K] [Algebra K O] (χ : K →+* C) (ε : C ⊗[ℤ] O) :
    Submodule C (primDR B) :=
  eigSub ρ χ ⊓ LinearMap.range (tensorPull ρ ε)
theorem primPull_opPull {ρ : RingAct B O} {ρ' : RingAct B' O} {u : B' ⟶ B}
    (hu : GlobalTheory.IwLevel.IsLin ρ' ρ u) (x : O) :
    haveI := hu.hom
    primPull (dp0 C) (𝟙 _) u ∘ₗ opPull ρ x = opPull ρ' x ∘ₗ primPull (dp0 C) (𝟙 _) u := by
  haveI := hu.hom
  haveI := ρ.hom
  haveI := ρ'.hom
  unfold opPull
  rw [← primPull_comp, ← primPull_comp]
  exact primPull_congr (hu.comm x).symm
theorem primPull_tensorPull {ρ : RingAct B O} {ρ' : RingAct B' O} {u : B' ⟶ B}
    (hu : GlobalTheory.IwLevel.IsLin ρ' ρ u) (z : C ⊗[ℤ] O) :
    haveI := hu.hom
    primPull (dp0 C) (𝟙 _) u ∘ₗ tensorPull ρ z = tensorPull ρ' z ∘ₗ primPull (dp0 C) (𝟙 _) u := by
  haveI := hu.hom
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => rw [tensorPull_tmul, tensorPull_tmul, LinearMap.comp_smul, LinearMap.smul_comp,
      primPull_opPull hu]
  | add z z' hz hz' => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hz, hz']
def pullPart {ρ : RingAct B O} {ρ' : RingAct B' O} {K : Type} [CommRing K] [Algebra K O] (χ : K →+* C)
    (ε : C ⊗[ℤ] O) (u : B' ⟶ B) (hu : GlobalTheory.IwLevel.IsLin ρ' ρ u) : epsPart ρ χ ε →ₗ[C] epsPart ρ' χ ε :=
  haveI := hu.hom
  (primPull (dp0 C) (𝟙 _) u).restrict fun h hh ↦ by
    refine ⟨mem_eigSub.2 fun x ↦ ?_, ?_⟩
    · have e := LinearMap.congr_fun (primPull_opPull hu (algebraMap K O x)) h
      simp only [LinearMap.comp_apply] at e
      rw [← e, mem_eigSub.1 hh.1 x, map_smul]
    · obtain ⟨y, hy⟩ := hh.2
      refine ⟨primPull (dp0 C) (𝟙 _) u y, ?_⟩
      rw [← hy]
      exact (LinearMap.congr_fun (primPull_tensorPull hu ε) y).symm
end GlobalTheory.DeRham
namespace GlobalTheory.IwLevel
namespace Chain
variable {C : Type} [CommRing C] {A : Over (Sp C)} [GrpObj A] [IsCommMonObj A] {O : Type} [Ring O]
  {ρ : RingAct A O} {𝔴 : Ideal O} {d n : ℕ} (X : Chain ρ 𝔴 d n)
def close (i : Fin (n + 1)) {a : O} (ha : a ∈ 𝔴) : X.B i ⟶ A :=
  (X.existsUnique_close i ha).exists.choose
theorem π_close (i : Fin (n + 1)) {a : O} (ha : a ∈ 𝔴) : X.π i ≫ X.close i ha = ρ.act a :=
  (X.existsUnique_close i ha).exists.choose_spec
instance close_isMonHom (i : Fin (n + 1)) {a : O} (ha : a ∈ 𝔴) : IsMonHom (X.close i ha) := by
  have h := X.π_deg i
  have := h.flat
  have := h.surj
  haveI := (X.π_lin i).hom
  haveI := ρ.hom a
  have e := X.π_close i ha
  haveI := GlobalTheory.FlatQuotient.epi_tensorHom (X.π i) (X.π i)
  refine ⟨?_, ?_⟩
  · rw [← IsMonHom.one_hom (X.π i), Category.assoc, e, IsMonHom.one_hom]
  · rw [← cancel_epi (X.π i ⊗ₘ X.π i)]
    calc (X.π i ⊗ₘ X.π i) ≫ μ ≫ X.close i ha = (μ ≫ X.π i) ≫ X.close i ha := by
          rw [IsMonHom.mul_hom (X.π i), Category.assoc]
      _ = μ ≫ ρ.act a := by rw [Category.assoc, e]
      _ = (ρ.act a ⊗ₘ ρ.act a) ≫ μ := IsMonHom.mul_hom _
      _ = (X.π i ⊗ₘ X.π i) ≫ (X.close i ha ⊗ₘ X.close i ha) ≫ μ := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, e]
theorem close_isLin (i : Fin (n + 1)) {a : O} (ha : a ∈ 𝔴) (hc : ∀ x, a * x = x * a) :
    IsLin (X.act i) ρ (X.close i ha) := by
  refine ⟨X.close_isMonHom i ha, fun x ↦ ?_⟩
  have h := X.π_deg i
  have := h.flat
  have := h.surj
  haveI := GlobalTheory.FlatQuotient.epi_of_flat_surjective (X.π i)
  rw [← cancel_epi (X.π i), ← Category.assoc, ← (X.π_lin i).comm, Category.assoc, X.π_close,
    ← Category.assoc, X.π_close, ← ρ.map_mul, ← ρ.map_mul, hc]
theorem isLin_eqToHom {i j : Fin (n + 1)} (h : i = j) :
    IsLin (X.act i) (X.act j) (eqToHom (congrArg X.B h)) := by
  subst h
  simpa using IsLin.id (X.act i)
def stepRev (j : Fin n) : X.B (Fin.rev j.succ) ⟶ X.B (Fin.rev j.castSucc) :=
  eqToHom (congrArg X.B (Fin.rev_succ j)) ≫ X.φ (Fin.rev j) ≫
    eqToHom (congrArg X.B (Fin.rev_castSucc j).symm)
theorem stepRev_isLin (j : Fin n) : IsLin (X.act _) (X.act _) (X.stepRev j) :=
  (X.isLin_eqToHom (Fin.rev_succ j)).comp ((X.φ_lin _).comp (X.isLin_eqToHom (Fin.rev_castSucc j).symm))
def closeRev {a : O} (ha : a ∈ 𝔴) : X.B (Fin.rev 0) ⟶ X.B (Fin.rev (Fin.last n)) :=
  eqToHom (congrArg X.B (Fin.rev_zero n)) ≫ X.close (Fin.last n) ha ≫ X.π 0 ≫
    eqToHom (congrArg X.B (Fin.rev_last n).symm)
theorem closeRev_isLin {a : O} (ha : a ∈ 𝔴) (hc : ∀ x, a * x = x * a) :
    IsLin (X.act _) (X.act _) (X.closeRev ha) :=
  (X.isLin_eqToHom (Fin.rev_zero n)).comp ((X.close_isLin _ ha hc).comp
    (X.π_zero_lin.comp (X.isLin_eqToHom (Fin.rev_last n).symm)))
open GlobalTheory.DeRham in

def drChain {K : Type} [CommRing K] [Algebra K O] (χ : K →+* C) (ε : C ⊗[ℤ] O) {a : O} (ha : a ∈ 𝔴)
    (hc : ∀ x, a * x = x * a) : GlobalTheory.SSG.DRChain.{1} C n where
  M j := epsPart (X.act (Fin.rev j)) χ ε
  f j := pullPart χ ε (X.stepRev j) (X.stepRev_isLin j)
  g := pullPart χ ε (X.closeRev ha) (X.closeRev_isLin ha hc)
  ω j := (PrimitiveSubmodule (X.B (Fin.rev j))).comap (epsPart (X.act (Fin.rev j)) χ ε).subtype
end Chain
section HT
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {C : Type} [CommRing C] {σ : R →+* C}
def HTIw.drChain {o : Obj b N (spMap σ)} {w : Ideal (𝓞 D.F)} (c : HTIw o w) (i : Fin D.a)
    (ε : C ⊗[ℤ] D.O) {a : 𝓞 D.F} (ha : a ∈ w) : GlobalTheory.SSG.DRChain.{1} C D.n :=
  Chain.drChain c (σ.comp (b.t i)) ε (Ideal.mem_map_of_mem (algebraMap (𝓞 D.F) D.O) ha)
    (fun x ↦ Algebra.commutes a x)
end HT
end GlobalTheory.IwLevel
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
def Datum.splitIdem (D : Datum p) {C : Type} [CommRing C] (e : ℤ_[p] →+* C) : C ⊗[ℤ] D.O :=
  TensorProduct.comm ℤ D.O C (TensorProduct.map LinearMap.id e.toAddMonoidHom.toIntLinearMap
    (D.splitP.some.symm (Matrix.single ⟨0, D.m_pos⟩ ⟨0, D.m_pos⟩ 1)))
end GlobalTheory.UPel.HT
section Basic₂
open GlobalTheory.SSG
variable {C : Type} [CommRing C]
example (n : ℕ) [NeZero n] : (DRChain.ofLMPoint (LMPoint.worst (C := C) n)).g = LinearMap.id := rfl
example : (DRChain.ofLMPoint (LMPoint.worst (C := C) 1)).comp (Fin.last 1) (fun _ ↦ 1) = 0 := by
  rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, DRChain.comp_succ]
  change stdStep (0 : C) (0 : Fin 1) (fun _ ↦ 1) = 0
  funext j
  fin_cases j
  simp only [stdStep, LinearMap.coe_mk, AddHom.coe_mk]
  simp
example {O : Type} [Ring O] {B : Over (Sp C)} [GrpObj B] [IsCommMonObj B] (ρ : RingAct B O) :
    GlobalTheory.DeRham.tensorPull ρ (1 ⊗ₜ 1) = 1 := by
  rw [GlobalTheory.DeRham.tensorPull_tmul, GlobalTheory.DeRham.opPull_one, one_smul]
end Basic₂
section ExampleHT
open GlobalTheory.UPel.HT GlobalTheory.IwLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {C : Type} [CommRing C] {σ : R →+* C}
example {o : Obj b N (spMap σ)} {w : Ideal (𝓞 D.F)} (c : HTIw o w) (i : Fin D.a) (ε : C ⊗[ℤ] D.O)
    {a : 𝓞 D.F} (ha : a ∈ w) (j : Fin (D.n + 1)) :
    (c.drChain i ε ha).M j = GlobalTheory.DeRham.epsPart (c.act (Fin.rev j)) (σ.comp (b.t i)) ε := rfl
example {o : Obj b N (spMap σ)} {w : Ideal (𝓞 D.F)} (c : HTIw o w) (i : Fin D.a) (ε : C ⊗[ℤ] D.O)
    {a : 𝓞 D.F} (ha : a ∈ w) (j : Fin D.n)
    (h : GlobalTheory.DeRham.epsPart (c.act (Fin.rev j.castSucc)) (σ.comp (b.t i)) ε) :
    haveI := (Chain.stepRev_isLin c j).hom
    ((show GlobalTheory.DeRham.epsPart (c.act (Fin.rev j.succ)) (σ.comp (b.t i)) ε from (c.drChain i ε ha).f j h) :
      GlobalTheory.DeRham.primDR (c.B (Fin.rev j.succ))) =
      GlobalTheory.DeRham.primPull (GlobalTheory.Cris.dp0 C) (𝟙 _) (Chain.stepRev c j) (h : GlobalTheory.DeRham.primDR _) := rfl
end ExampleHT


