-- Prove2me | Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FWExist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:59:41.866027+00:00
-- url     : https://prove2.me/theorems/f0744a29-f0ec-5b3a-b7a7-762635de52ca
-- title:
--   FWExist
-- statement:
--   Definitions and structural lemmas for FWExist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FWExist.lean

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_NTheta_lamAt_add_add_le
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_fe.hex_ed.Thm_Formalism_L2_Pj_nrmOf_smul
import Theorems.hex_50.hex_ec.Thm_Formalism_L2_Pj_one_lt_absNorm_real
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
section Gen
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
variable (L) in

def crd (b : Basis (Fin n) K C) : C →ₗ[K] (Fin n → L) :=
  (Algebra.linearMap K L).compLeft (Fin n) ∘ₗ b.equivFun.toLinearMap
theorem crd_apply (b : Basis (Fin n) K C) (f : C) (k : Fin n) : crd L b f k = algebraMap K L (b.repr f k) := rfl
theorem crd_injective (b : Basis (Fin n) K C) : Function.Injective (crd L b) := fun _ _ h =>
  b.ext_elem fun k => (algebraMap K L).injective (congrFun h k)
theorem crd_basis (b : Basis (Fin n) K C) (k : Fin n) : crd L b (b k) = Pi.single k 1 := by
  funext l
  rw [crd_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : k = l
  · simp [h]
  · simp [h, Ne.symm h]
def extB (σ : L →+* ℂ) (w : Fin n → H) : (Fin n → L) →ₛₗ[σ] H where
  toFun x := ∑ k, σ (x k) • w k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]
theorem extB_apply (σ : L →+* ℂ) (w : Fin n → H) (x : Fin n → L) : extB σ w x = ∑ k, σ (x k) • w k := rfl
theorem extB_crd (σ : L →+* ℂ) (b : Basis (Fin n) K C) (jK : C →ₛₗ[σ.comp (algebraMap K L)] H) (f : C) :
    extB σ (fun k => jK (b k)) (crd L b f) = jK f := by
  conv_rhs => rw [← b.sum_repr f]
  rw [map_sum, extB_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, crd_apply]
  rfl
variable (K C) in

abbrev HasB (n : ℕ) : Prop := Nonempty (Basis (Fin n) K C)
variable (K L C) in
open Classical in

def crdOr (n : ℕ) : C →ₗ[K] (Fin n → L) := if h : HasB K C n then crd L h.some else 0
variable (K C) in
open Classical in

def bOr (n : ℕ) : Fin n → C := if h : HasB K C n then h.some else 0
theorem crdOr_eq (h : HasB K C n) : crdOr K L C n = crd L h.some := dif_pos h
theorem bOr_eq (h : HasB K C n) : bOr K C n = h.some := dif_pos h
theorem crdOr_injective (h : HasB K C n) : Function.Injective (crdOr K L C n) := crdOr_eq (L := L) h ▸ crd_injective _
variable (K L C) in
open Classical in

def secOr (n : ℕ) : LinearMap.range (crdOr K L C n) →ₗ[K] C :=
  if h : Function.Injective (crdOr K L C n) then (LinearEquiv.ofInjective _ h).symm.toLinearMap else 0
theorem secOr_apply (h : HasB K C n) (f : C) :
    secOr K L C n (LinearEquiv.ofInjective _ (crdOr_injective h) f) = f := by
  rw [secOr, dif_pos (crdOr_injective h)]
  exact LinearEquiv.symm_apply_apply _ f
theorem extB_crdOr (h : HasB K C n) (σ : L →+* ℂ) (jK : C →ₛₗ[σ.comp (algebraMap K L)] H) (f : C) :
    extB σ (fun k => jK (bOr K C n k)) (crdOr K L C n f) = jK f := by
  rw [crdOr_eq h, bOr_eq h]
  exact extB_crd σ _ jK f
def EvEx (σ : K →+* ℂ) (ev : H → X) (φ : C → X) : Prop := ∃ j : C →ₛₗ[σ] H, ∀ f, ev (j f) = φ f
open Classical in

def evOr (σ : K →+* ℂ) (ev : H → X) (φ : C → X) : C →ₛₗ[σ] H := if h : EvEx σ ev φ then h.choose else 0
theorem evOr_spec {σ : K →+* ℂ} {ev : H → X} {φ : C → X} (h : EvEx σ ev φ) (f : C) : ev (evOr σ ev φ f) = φ f := by
  rw [evOr, dif_pos h]
  exact h.choose_spec f
variable {G : Type} [Group G] {WL : Type} [AddCommGroup WL] [Module L WL]
def resK [Module K WL] [IsScalarTower K L WL] (σ : L →+* ℂ) (j : WL →ₛₗ[σ] H) (ι : C →ₗ[K] WL) :
    C →ₛₗ[σ.comp (algebraMap K L)] H where
  toFun f := j (ι f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' a f := by
    rw [LinearMap.map_smul, ← algebraMap_smul L a, map_smulₛₗ]
    rfl
def RhoIs (σ : L →+* ℂ) (j : WL →ₛₗ[σ] H) (e : H →ₗ[ℂ] X) (act : G → X →ₗ[ℂ] X) (chi : G →* Lˣ)
    (ρ : G →* (WL →ₗ[L] WL)) : Prop :=
  ∀ g x, e (j (ρ g x)) = σ ((chi g : Lˣ) : L) • act g (e (j x))
open Classical in

def rhoOr (σ : L →+* ℂ) (j : WL →ₛₗ[σ] H) (e : H →ₗ[ℂ] X) (act : G → X →ₗ[ℂ] X) (chi : G →* Lˣ) :
    G →* (WL →ₗ[L] WL) :=
  if h : ∃ ρ, RhoIs σ j e act chi ρ then h.choose else 1
variable (L) in

def rhoB (b : Basis (Fin n) K C) (ρC : G →* (C →ₗ[K] C)) : G →* ((Fin n → L) →ₗ[L] (Fin n → L)) where
  toFun g := Matrix.toLin' ((LinearMap.toMatrix b b (ρC g)).map (algebraMap K L))
  map_one' := by
    rw [map_one, LinearMap.toMatrix_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
    rfl
  map_mul' g g' := by
    rw [map_mul, LinearMap.toMatrix_mul, Matrix.map_mul, Matrix.toLin'_mul]
    rfl
end Gen
section Ext
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
variable {Rg : Type} [CommRing Rg] [Algebra K Rg] [Algebra (𝓞 K) Rg] [IsScalarTower (𝓞 K) K Rg]
def FullLat (Cs : Submodule K Rg) (Vs : HeightOneSpectrum (𝓞 K) → Set (Rg → EReal)) (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) : Prop :=
  Submodule.IsLattice K (latOf Cs Vs hV)
end Ext
section Nrm
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
theorem nrmOf_nonneg (v : EReal) : 0 ≤ nrmOf la v := by
  unfold nrmOf
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem nrmOf_top : nrmOf la ⊤ = 0 := by simp [nrmOf]
theorem nrmOf_anti {v w : EReal} (hv : v ≠ ⊥) (h : v ≤ w) : nrmOf la w ≤ nrmOf la v := by
  by_cases hw : w = ⊤
  · rw [hw, nrmOf_top]; exact nrmOf_nonneg la v
  have hv' : v ≠ ⊤ := fun h' => hw (top_le_iff.1 (h' ▸ h))
  simp only [nrmOf, if_neg hw, if_neg hv']
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_real la).le (neg_le_neg (EReal.toReal_le_toReal h hv hw))
end Nrm
section NrmM
variable {D : D7} (T : Core D) (j : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtM j la)
theorem nrmM_zero : T.nrmM j la y 0 = 0 := by
  rw [Core.nrmM, (isVal_valSet la y.1 y.2).zero, nrmOf_top]
theorem nrmM_add (f g : T.R j) : T.nrmM j la y (f + g) ≤ max (T.nrmM j la y f) (T.nrmM j la y g) := by
  have hv := isVal_valSet la y.1 y.2
  have h := hv.add f g
  rcases le_total (y.1 f) (y.1 g) with h1 | h1
  · rw [min_eq_left h1] at h
    exact (nrmOf_anti la (hv.ne_bot f) h).trans (le_max_left _ _)
  · rw [min_eq_right h1] at h
    exact (nrmOf_anti la (hv.ne_bot g) h).trans (le_max_right _ _)
theorem nrmM_smul (a : T.Q.c.F) (f : T.R j) : T.nrmM j la y (a • f) = FinitePlace.mk la a * T.nrmM j la y f := by
  have hv := isVal_valSet la y.1 y.2
  by_cases ha : a = 0
  · rw [ha, zero_smul, nrmM_zero, map_zero, zero_mul]
  · rw [Core.nrmM, hv.smul a f ha]
    exact nrmOf_smul la ha (hv.ne_bot f)
end NrmM
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Collected
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
abbrev updFW (nW : Fin D.R.m → ℕ)
    (FW : ∀ i, FormsL D.what₂.LL Ks (Fin (nW i) → D.what₂.LL) (fun σ => (R.HW i σ).H) G) : RealDat D A Ks :=
  { R with nW := nW, FW := FW }
def evAt (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (v : (R.MW i σ).Vec) (h : (R.HW i σ).H) : GA D (Wc D i) → ℂ :=
  (R.HW i σ).e h v
def actW (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (g : G) : MMap (R.MW i σ) →ₗ[ℂ] MMap (R.MW i σ) :=
  postOn _ (actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g))
def chiC (i : Fin D.R.m) (g : G) : ℂˣ :=
  ∏ PP : R.Pg, R.chi ((i : ℕ) + 1) PP.1 (Matrix.GeneralLinearGroup.det (R.eG g PP))
def ChiIs (i : Fin D.R.m) (chi : G →* D.what₂.LLˣ) : Prop :=
  ∀ g, D.what₂.embLL ((chi g : D.what₂.LLˣ) : D.what₂.LL) = (chiC R i g : ℂ)
open Classical in

def chiTop (i : Fin D.R.m) : G →* D.what₂.LLˣ := if h : ∃ chi, ChiIs R i chi then h.choose else 1
def ChiVal : Prop :=
  ∀ i : Fin D.R.m, ∀ PP ∈ R.Pg, ∀ x, ((R.chi ((i : ℕ) + 1) PP x : ℂˣ) : ℂ) ∈ D.what₂.embLL.fieldRange
def RhoTie : Prop :=
  ∀ i, (∃ ρ, RhoIs (sg0 D A) ((R.FW i).j (sg0 D A)) (R.HW i _).e (actW R i _) (R.FW i).chi ρ) →
    RhoIs (sg0 D A) ((R.FW i).j (sg0 D A)) (R.HW i _).e (actW R i _) (R.FW i).chi (R.FW i).ρ
def IsUnitV {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} (v : M.Vec) : Prop := ∀ τ, ‖(v τ : M.H τ)‖ = 1
end Collected
section Top
variable (T : CoreJ D)
abbrev Cu (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) : Type :=
  T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n
instance (priority := high) cuGroup (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) : AddCommGroup (Cu T κ i) :=
  Submodule.addCommGroup _
instance (priority := high) cuModule (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) : Module T.Q.c.F (Cu T κ i) :=
  Submodule.module _
def nTop (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) : ℕ := finrank T.Q.c.F (Cu T κ i)
def phiC {j : ℕ} {σ : T.Q.c.F →+* ℂ} {W : HSp D} (hV : T.V j σ = W) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (f : T.R j) :
    GA D W → ℂ :=
  hV ▸ T.phiJ j σ a f
theorem inR (i : Fin D.R.m) : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
theorem eO_injective (h : T.Q.PinField) : Function.Injective (D.what₂.OtoLL.comp T.Q.eO.toRingHom) := fun x y hxy => by
  have h1 : ((x : T.Q.c.F) : ℂ) = ((y : T.Q.c.F) : ℂ) := by
    rw [← h x, ← h y]
    exact congrArg D.what₂.embLL hxy
  exact RingOfIntegers.coe_injective (Subtype.ext h1)
@[reducible] def algTop (h : T.Q.PinField) : Algebra T.Q.c.F D.what₂.LL :=
  (IsFractionRing.lift (K := T.Q.c.F) (eO_injective T h)).toAlgebra
variable [Algebra T.Q.c.F D.what₂.LL]
def AlgTie : Prop := ∀ x : 𝓞 T.Q.c.F, algebraMap T.Q.c.F D.what₂.LL (x : T.Q.c.F) = D.what₂.OtoLL (T.Q.eO x)
abbrev res (σ : D.what₂.LL →+* ℂ) : T.Q.c.F →+* ℂ := σ.comp (algebraMap T.Q.c.F D.what₂.LL)
abbrev resC (σ : D.what₂.LL →+* ℂ) : T.Q.c.F →+* ℂ := (starRingEnd ℂ).comp (res T σ)
variable (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
def JEvAt (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i) : Prop :=
  EvEx (res T σ) (evAt R i σ (v₀ i σ)) fun f : Cu T κ i => phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1))
def JEvExists : Prop :=
  ∀ i σ, GoodEmb T.Q.c (res T σ) → ∀ hV, JEvAt T R κ v₀ i σ hV
def phiBar {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (hV : T.V ((i : ℕ) + 1) (resC T σ) = Wc D i) (f : Cu T κ i) :
    GA D (Wc D i) → ℂ :=
  fun g => starRingEnd ℂ (phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1)) g)
def JEvBarAt (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (hV : T.V ((i : ℕ) + 1) (resC T σ) = Wc D i) : Prop :=
  ∃ v : (R.MW i σ).Vec, IsUnitV v ∧ EvEx (res T σ) (evAt R i σ v) (phiBar T κ hV)
def JEvBar : Prop :=
  ∀ i σ, ¬ GoodEmb T.Q.c (res T σ) → ∀ hV, JEvBarAt T R κ i σ hV
open Classical in

def jTop (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : Cu T κ i →ₛₗ[res T σ] (R.HW i σ).H :=
  if GoodEmb T.Q.c (res T σ) then
    if hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i then
      evOr (res T σ) (evAt R i σ (v₀ i σ)) fun f : Cu T κ i => phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1))
    else 0
  else if h : ∃ hV, JEvBarAt T R κ i σ hV then
    evOr (res T σ) (evAt R i σ h.choose_spec.choose) (phiBar T κ h.choose)
  else 0
theorem jTop_good {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (hσ : GoodEmb T.Q.c (res T σ))
    (hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i) (h : JEvAt T R κ v₀ i σ hV) (f : Cu T κ i) :
    evAt R i σ (v₀ i σ) (jTop T R κ v₀ i σ f) = phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1)) := by
  rw [jTop, if_pos hσ, dif_pos hV]
  exact evOr_spec h f
theorem jTop_good0 {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (hσ : GoodEmb T.Q.c (res T σ))
    (hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i) (h : ¬ JEvAt T R κ v₀ i σ hV) : jTop T R κ v₀ i σ = 0 := by
  rw [jTop, if_pos hσ, dif_pos hV]
  exact dif_neg h
def jL (i : Fin D.R.m) (n : ℕ) (σ : D.what₂.LL →+* ℂ) : (Fin n → D.what₂.LL) →ₛₗ[σ] (R.HW i σ).H :=
  extB σ fun k => jTop T R κ v₀ i σ (bOr T.Q.c.F (Cu T κ i) n k)
def formsN (i : Fin D.R.m) (n : ℕ) : FormsL D.what₂.LL T.Q.c.F (Fin n → D.what₂.LL) (fun σ => (R.HW i σ).H) G where
  WK := LinearMap.range (crdOr T.Q.c.F D.what₂.LL (Cu T κ i) n)
  Pt := T.PtM ((i : ℕ) + 1)
  nrm la y w := T.nrmM ((i : ℕ) + 1) la y (secOr T.Q.c.F D.what₂.LL (Cu T κ i) n w : T.R ((i : ℕ) + 1))
  nrm_nonneg la _ _ := nrmOf_nonneg la _
  nrm_zero la y := by rw [map_zero]; exact nrmM_zero T.toCore _ la y
  nrm_add la y w w' := by rw [map_add]; exact nrmM_add T.toCore _ la y _ _
  nrm_smul la y a w := by
    rw [LinearMap.map_smul]
    exact nrmM_smul T.toCore _ la y a _
  towKs := inferInstance
  ρ := rhoOr (sg0 D A) (jL T R κ v₀ i n _) (R.HW i _).e (actW R i _) (chiTop R i)
  chi := chiTop R i
  j := jL T R κ v₀ i n
def formsOfTop (i : Fin D.R.m) : FormsL D.what₂.LL T.Q.c.F (Fin (R.nW i) → D.what₂.LL) (fun σ => (R.HW i σ).H) G :=
  formsN T R κ v₀ i (R.nW i)
abbrev topN (n : Fin D.R.m → ℕ) : RealDat D A T.Q.c.F := updFW R n fun i => formsN T R κ v₀ i (n i)
abbrev topR : RealDat D A T.Q.c.F := topN T R κ v₀ (nTop T κ)
def FWEq : Prop := ∀ i, R.FW i = formsOfTop T R κ v₀ i
def DimMatch : Prop := ∀ i, R.nW i = nTop T κ i
def FormsExist : Prop := Nonempty (FWTie T (topN T R κ v₀ R.nW) κ v₀)
def FormsExistTop : Prop := Nonempty (FWTie T (topR T R κ v₀) κ v₀)
theorem isKsForm_formsN {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m) : (formsN T R κ v₀ i m).IsKsForm := by
  have e : crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m = crd D.what₂.LL hb.some := crdOr_eq hb
  have e1 : (fun k => crd D.what₂.LL hb.some (hb.some k)) = Pi.basisFun D.what₂.LL (Fin m) :=
    funext fun k => (crd_basis _ k).trans (Pi.basisFun_apply _ _ k).symm
  refine ⟨m, fun k => crd D.what₂.LL hb.some (hb.some k), fun k => ⟨hb.some k, by rw [e]⟩, ?_, ?_, ?_, ?_⟩
  · exact hb.some.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (crd_injective _))
  · show Submodule.span T.Q.c.F (Set.range (crd D.what₂.LL hb.some ∘ hb.some)) = LinearMap.range (crdOr _ _ _ m)
    rw [e, Set.range_comp, Submodule.span_image, hb.some.span_eq, Submodule.map_top]
  · rw [e1]; exact (Pi.basisFun _ _).linearIndependent
  · rw [e1]; exact (Pi.basisFun _ _).span_eq
theorem jL_crdOr {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m) (σ : D.what₂.LL →+* ℂ) (f : Cu T κ i) :
    jL T R κ v₀ i m σ (crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m f) = jTop T R κ v₀ i σ f :=
  extB_crdOr hb σ (jTop T R κ v₀ i σ) f
theorem jL_eq_zero {i : Fin D.R.m} (m : ℕ) {σ : D.what₂.LL →+* ℂ} (h : jTop T R κ v₀ i σ = 0) : jL T R κ v₀ i m σ = 0 :=
  LinearMap.ext fun x => by
    rw [jL, h, extB_apply]
    simp
def KapIs : Prop :=
  ∀ (i : Fin D.R.m) (τ : D.what₂.Tau),
    (∀ k : Fin (D.R.sigW ((i : ℕ) + 1)).1, (κ i).aP τ k = aPl D i ((Wc D i).sig (tauE D τ)).1 τ k) ∧
    (∀ k : Fin (D.R.sigW ((i : ℕ) + 1)).2,
      (κ i).aM τ k = aMi D i ((Wc D i).sig (tauE D τ)).1 ((Wc D i).sig (tauE D τ)).2 τ k) ∧ (κ i).n = D.R.nV
variable (D) in

def KapDom : Prop :=
  (∀ (i : Fin D.R.m) (τ : D.what₂.Tau),
    (Antitone fun k : Fin (D.R.sigW ((i : ℕ) + 1)).1 => aPl D i ((Wc D i).sig (tauE D τ)).1 τ k) ∧
    Antitone fun k : Fin (D.R.sigW ((i : ℕ) + 1)).2 =>
      aMi D i ((Wc D i).sig (tauE D τ)).1 ((Wc D i).sig (tauE D τ)).2 τ k) ∧ Even D.R.nV
variable (D) in
theorem kapDom : KapDom D := by
  refine ⟨fun i τ => ?_, ?_⟩
  · rw [show (Wc D i).sig (tauE D τ) = D.R.sigW ((i : ℕ) + 1) from D.sp.W_sigval _ (inR i).1 (inR i).2 _]
    have hi := i.2
    have hr : (D.R.sigW ((i : ℕ) + 1)).1 + (D.R.sigW ((i : ℕ) + 1)).2 = D.R.r := by
      have := D.R.m_add_three_le_k
      simp only [Ranks.sigW, Ranks.r]
      omega
    generalize (D.R.sigW ((i : ℕ) + 1)).1 = p at *
    generalize (D.R.sigW ((i : ℕ) + 1)).2 = q at *
    refine ⟨fun k k' hk => ?_, fun k k' hk => ?_⟩
    · have h1 : (k : ℕ) ≤ k' := hk
      have h2 := k'.2
      have h3 := Formalism.L2.NTheta.lamAt_add_add_le (D.hc τ) (k' - k) k (by omega)
      rw [show (k : ℕ) + (k' - k) = k' by omega, Nat.cast_sub h1] at h3
      simp only [aPl, if_pos k.2, if_pos k'.2]
      exact Int.toNat_le_toNat (Int.floor_le_floor (by linarith))
    · have h1 : (k : ℕ) ≤ k' := hk
      have h2 := k'.2
      have h3 := Formalism.L2.NTheta.lamAt_add_add_le (D.hc τ) (k' - k) (p + (q - k') - 1) (by omega)
      rw [show p + (q - k') - 1 + ((k' : ℕ) - k) = p + (q - k) - 1 by omega, Nat.cast_sub h1] at h3
      simp only [aMi, if_pos k.2, if_pos k'.2, Nat.cast_sub k.2.le, Nat.cast_sub k'.2.le]
      exact Int.toNat_le_toNat (Int.floor_le_floor (by linarith))
  · obtain ⟨a, ha⟩ := D.R.k_even
    obtain ⟨b, hb⟩ := D.R.m_even
    obtain ⟨c, hc⟩ := D.R.t_odd
    have := D.R.two_le_m
    exact ⟨a + b + c, by simp only [Ranks.nV, Ranks.r]; omega⟩
variable (D) in

def kapTop (i : Fin D.R.m) : WeightFamilies.Wt D ((i : ℕ) + 1) :=
  ⟨_, _, fun τ => ((kapDom D).1 i τ).1, fun τ => ((kapDom D).1 i τ).2, D.R.nV, (kapDom D).2⟩
def ChiTie : Prop := ∀ i : Fin D.R.m, T.chiW ((i : ℕ) + 1) T.toCore.σ₀ = R.mu0 ((i : ℕ) + 1)
def IsBaseClassLevelAdapted : Prop :=
  ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), GoodEmb T.Q.c (res T σ) → IsModelBaseFrameFamily (R.MW i σ) (rank_Wc i) (T.x₀ ((i : ℕ) + 1) (res T σ))
structure TieIn : Prop where
  laws : LawsJ T
  alg : AlgTie T
  kap : KapIs κ
  hv₀ : ∀ i σ, IsChosenExtremalVector R i σ (v₀ i σ)
  chiR : ChiR T R
  x0 : IsBaseClassLevelAdapted T R
def tieN (n : Fin D.R.m → ℕ) (h : TieIn T R κ v₀) (hb : ∀ i, HasB T.Q.c.F (Cu T κ i) (n i)) :
    FWTie T (topN T R κ v₀ n) κ v₀ where
  alg_eq := h.alg
  e i := LinearEquiv.ofInjective _ (crdOr_injective (hb i))
  ks i := isKsForm_formsN T R κ v₀ (hb i)
  kap := h.kap
  pt _ _ := Equiv.refl _
  nrm_eq i la y f := congrArg (fun g : Cu T κ i => T.nrmM ((i : ℕ) + 1) la y (g : T.R ((i : ℕ) + 1))) (secOr_apply (hb i) f)
  laws := h.laws
  hv₀ := h.hv₀
  chiR := h.chiR
  x0 := h.x0
  ev0 i σ hσ hV hj := jL_eq_zero T R κ v₀ (n i) (jTop_good0 T R κ v₀ hσ hV fun h' => hj ⟨jL T R κ v₀ i (n i) σ, fun f =>
    (congrArg (evAt R i σ (v₀ i σ)) (jL_crdOr T R κ v₀ (hb i) σ f)).trans (jTop_good T R κ v₀ hσ hV h' f)⟩)
  ev i σ hσ hV hj f :=
    (congrArg (evAt R i σ (v₀ i σ)) (jL_crdOr T R κ v₀ (hb i) σ f)).trans
      (jTop_good T R κ v₀ hσ hV ⟨resK σ hj.choose (crdOr T.Q.c.F D.what₂.LL (Cu T κ i) (n i)), hj.choose_spec⟩ f)
end Top
section Comparison₂
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
def FWTie.jK (t : FWTie T R κ v₀) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : Cu T κ i →ₛₗ[res T σ] (R.HW i σ).H :=
  resK σ ((R.FW i).j σ) ((R.FW i).WK.subtype ∘ₗ (t.e i).toLinearMap)
def FWTie.Evaluates (t : FWTie T R κ v₀) : Prop :=
  ∀ (i : Fin D.R.m) σ, GoodEmb T.Q.c (res T σ) → ∀ (hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i) (f : Cu T κ i),
    evAt R i σ (v₀ i σ) (t.jK i σ f) = phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1))
variable (T R v₀) in

def EvInj : Prop := ∀ i σ, GoodEmb T.Q.c (res T σ) → Function.Injective (evAt R i σ (v₀ i σ))
def BarTie (t : FWTie T R κ v₀) : Prop :=
  ∀ i σ, ¬ GoodEmb T.Q.c (res T σ) → ∀ hV,
    (JEvBarAt T R κ i σ hV → ∃ v : (R.MW i σ).Vec, IsUnitV v ∧ ∀ f, evAt R i σ v (t.jK i σ f) = phiBar T κ hV f) ∧
      (¬ JEvBarAt T R κ i σ hV → (R.FW i).j σ = 0)
end Comparison₂
section Rows
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
def IntAll {i : Fin D.R.m} (f : Cu T κ i) : Prop :=
  ∀ la (y : T.PtM ((i : ℕ) + 1) la), 0 ≤ y.1 (f : T.R ((i : ℕ) + 1))
def JUnif : Prop :=
  ∀ i σ, (∀ (m : ℕ) (b : Fin m → Cu T κ i), LinearIndependent T.Q.c.F b →
      LinearIndependent ℂ fun k => jTop T R κ v₀ i σ (b k)) ∧
    Submodule.span ℂ (Set.range (jTop T R κ v₀ i σ)) = ⊤
def IsGeoAct (i : Fin D.R.m) (ρC : G →* (Cu T κ i →ₗ[T.Q.c.F] Cu T κ i)) : Prop :=
  (∀ σ g f, (R.HW i σ).e (jTop T R κ v₀ i σ (ρC g f)) =
      σ ((chiTop R i g : D.what₂.LLˣ) : D.what₂.LL) • actW R i σ g ((R.HW i σ).e (jTop T R κ v₀ i σ f))) ∧
    ∀ g f, IntAll T κ f → IntAll T κ (ρC g f)
def GeoAct : Prop := ∀ i, ∃ ρC, IsGeoAct T R κ v₀ i ρC
def LatFull : Prop :=
  ∀ i : Fin D.R.m, FullLat (T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n)
    (valSet (T.Q.Xo _) T.Q.c (algCls (T.Q.Xo _) T.Q.c)) fun la => isVal_valSet la
def FormsExistAll : Prop :=
  ∃ t : FWTie T (topR T R κ v₀) κ v₀, RhoTie (topR T R κ v₀) ∧ BarTie t ∧ (topR T R κ v₀).grp_chiW
end Rows
end Formalism.IndefR.FWT


