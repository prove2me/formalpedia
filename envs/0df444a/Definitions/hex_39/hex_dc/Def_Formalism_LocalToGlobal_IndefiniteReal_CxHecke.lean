-- Prove2me | Definitions.hex_39.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxHecke
-- name    : Formalism_LocalToGlobal_IndefiniteReal_CxHecke
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:56.041659+00:00
-- url     : https://prove2.me/theorems/39dc882e-48f0-5f03-bc15-3091ea43dbbb
-- title:
--   Cx Hecke
-- statement:
--   Definitions and structural lemmas for Cx Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxHecke.lean

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d


set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem cpt_smul (σ : K →+* ℂ) {n : ℕ} (a : K) (x : Fin n → K) : cpt σ (a • x) = σ a • cpt σ x := by
  funext i
  simp [cpt]
theorem relMat_op_key (σ : K →+* ℂ) {E : Type} [AddCommGroup E] [Module ℂ E] {D : ℕ} (f : (Fin D → ℂ) →ₗ[ℂ] E)
    (S : Module.End ℂ E) (hS : ∀ y, S (f y) ∈ LinearMap.range f) (hr : IsRat σ (relMat f (S ∘ₗ f)))
    (x : Fin D → K) :
    f (cpt σ ((kMat σ (relMat f (S ∘ₗ f))).mulVec x)) = S (f (cpt σ x)) := by
  have hsol : ∀ e ∈ LinearMap.range f, f (solve f e) = e := by
    rintro e ⟨y, rfl⟩
    have h : ∃ y', f y' = f y := ⟨y, rfl⟩
    simp only [solve, dif_pos h]
    exact h.choose_spec
  have hk : ∀ i k, σ (kOf σ (relMat f (S ∘ₗ f) i k)) = relMat f (S ∘ₗ f) i k := by
    intro i k
    obtain ⟨a, ha⟩ := hr i k
    have h : ∃ a : K, σ a = relMat f (S ∘ₗ f) i k := ⟨a, ha⟩
    simp only [kOf, dif_pos h]
    exact h.choose_spec
  have hc : cpt σ ((kMat σ (relMat f (S ∘ₗ f))).mulVec x) = (relMat f (S ∘ₗ f)).mulVec (cpt σ x) := by
    funext i
    simp only [cpt, Matrix.mulVec, dotProduct, kMat, Matrix.map_apply, map_sum, map_mul, hk]
  rw [hc]
  have hv : ∀ v : Fin D → ℂ, v = ∑ k, v k • (Pi.single k (1 : ℂ) : Fin D → ℂ) := fun v => by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hcol : ∀ k, f (fun i => relMat f (S ∘ₗ f) i k) = S (f (Pi.single k 1)) := by
    intro k
    have h : (fun i => relMat f (S ∘ₗ f) i k) = solve f (S (f (Pi.single k 1))) := by
      funext i
      simp [relMat]
    rw [h, hsol _ (hS _)]
  have hM : (relMat f (S ∘ₗ f)).mulVec (cpt σ x) =
      ∑ k, (cpt σ x) k • (fun i => relMat f (S ∘ₗ f) i k) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hM, map_sum]
  conv_rhs => rw [hv (cpt σ x), map_sum, map_sum]
  simp only [map_smul, hcol]
theorem eig_transport (σ : K →+* ℂ) {E : Type} [AddCommGroup E] [Module ℂ E] {D : ℕ} {H : Type}
    (f : (Fin D → ℂ) →ₗ[ℂ] E) (hf : Function.Injective f) (S : H → Module.End ℂ E)
    (hS : ∀ T y, S T (f y) ∈ LinearMap.range f) (hr : ∀ T, IsRat σ (relMat f (S T ∘ₗ f)))
    (P : Submodule ℂ E) (e : H → K)
    (hP : P ⊓ LinearMap.range f = (⨅ T, LinearMap.ker (S T - σ (e T) • LinearMap.id)) ⊓ LinearMap.range f) :
    P.comap (f.comp (cptL σ D)) =
      ⨅ T, LinearMap.ker (Matrix.toLin' (kMat σ (relMat f (S T ∘ₗ f))) - e T • LinearMap.id) := by
  have hcinj : ∀ {a b : Fin D → K}, cpt σ a = cpt σ b → a = b := fun h =>
    funext fun i => σ.injective (congrFun h i)
  have key : ∀ x, x ∈ P.comap (f.comp (cptL σ D)) ↔ f (cpt σ x) ∈ P := fun x => Iff.rfl
  ext x
  rw [key]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Matrix.toLin'_apply, sub_eq_zero]
  have hmem : f (cpt σ x) ∈ LinearMap.range f := LinearMap.mem_range_self f _
  constructor
  · intro hx T
    have h1 : f (cpt σ x) ∈ P ⊓ LinearMap.range f := Submodule.mem_inf.mpr ⟨hx, hmem⟩
    rw [hP] at h1
    have h2 := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp h1).1 T
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h2
    apply hcinj
    apply hf
    rw [relMat_op_key σ f (S T) (hS T) (hr T) x, cpt_smul, map_smul]
    exact h2
  · intro hx
    have h1 : f (cpt σ x) ∈ P ⊓ LinearMap.range f := by
      rw [hP]
      refine Submodule.mem_inf.mpr ⟨(Submodule.mem_iInf _).mpr fun T => ?_, hmem⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      have h3 := relMat_op_key σ f (S T) (hS T) (hr T) x
      rw [hx T, cpt_smul, map_smul] at h3
      exact h3.symm
    exact (Submodule.mem_inf.mp h1).1
namespace CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
  (cf : ConvFace Bs)
structure HeckeRowsC where

  hC : cf.Hk → Module.End ℂ X.EE

  maps : ∀ T, ∀ e ∈ X.EEl b, hC T e ∈ X.EEl b

  rat : ∀ T, IsRat Bs.v0.embedding (relMat (X.iC cr b Bs.μ0) (hC T ∘ₗ X.iC cr b Bs.μ0))

  eig : ∀ c, X.EEp c ⊓ X.EEl b =
    (⨅ T, LinearMap.ker (hC T - Bs.v0.embedding (cf.ev c T) • LinearMap.id)) ⊓ X.EEl b
structure HeckeWC where

  hC : ∀ j, cf.Hk → Module.End ℂ (X.W j)

  maps : ∀ j T y, hC j T (X.w0C b j y) ∈ LinearMap.range (X.w0C b j)

  rat : ∀ j T, IsRat Bs.v0.embedding (relMat (X.w0C b j) (hC j T ∘ₗ X.w0C b j))

  eig : ∀ j c, X.Wp j c ⊓ LinearMap.range (X.w0C b j) =
    (⨅ T, LinearMap.ker (hC j T - Bs.v0.embedding (cf.ev c T) • LinearMap.id)) ⊓ LinearMap.range (X.w0C b j)
variable {X cr b cf}
def HeckeRowsC.hEK (H : X.HeckeRowsC cr b cf) (T : cf.Hk) :
    Module.End K (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :=
  Matrix.toLin' (kMat Bs.v0.embedding (relMat (X.iC cr b Bs.μ0) (H.hC T ∘ₗ X.iC cr b Bs.μ0)))
def HeckeWC.hWK (H : X.HeckeWC b cf) (j : Bs.J) (T : cf.Hk) : Module.End K (Fin (X.dW b j) → K) :=
  Matrix.toLin' (kMat Bs.v0.embedding (relMat (X.w0C b j) (H.hC j T ∘ₗ X.w0C b j)))
theorem HeckeRowsC.maps' (h2 : X.H2 cr b) (H : X.HeckeRowsC cr b cf) (T : cf.Hk) (y) :
    H.hC T (X.iC cr b Bs.μ0 y) ∈ LinearMap.range (X.iC cr b Bs.μ0) := by
  rw [h2.2.2]
  apply H.maps
  rw [← h2.2.2]
  exact LinearMap.mem_range_self _ y
theorem HeckeRowsC.eigE (h2 : X.H2 cr b) (H : X.HeckeRowsC cr b cf) (c : Bs.Ix) :
    X.Ep cr b c = ⨅ T, LinearMap.ker (H.hEK T - cf.ev c T • LinearMap.id) := by
  have h := eig_transport Bs.v0.embedding (X.iC cr b Bs.μ0) h2.1 H.hC (H.maps' h2) H.rat (X.EEp c) (cf.ev c)
    (by rw [h2.2.2]; exact H.eig c)
  exact h
theorem HeckeWC.eigW (hk : X.KForm b) (he : X.EWnorm b) (hn : 0 < X.nP b) (H : X.HeckeWC b cf) (j : Bs.J)
    (c : Bs.Ix) :
    X.WpK b j c = ⨅ T, LinearMap.ker (H.hWK j T - cf.ev c T • LinearMap.id) := by
  have hinjW : Function.Injective (X.wC b j Bs.v0) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c' hc
    simp only [wC, lin, Fintype.linearCombination_apply] at hc
    funext i
    exact Fintype.linearIndependent_iff.mp (hk j Bs.v0).1 c' hc i
  have hinjE : Function.Injective (X.eW b j) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := he j x x
    rw [hx, inner_zero_left] at h
    have h' : ((X.nP b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h'' : ⟪x, x⟫_ℂ = 0 := (mul_eq_zero.mp h.symm).resolve_left h'
    exact inner_self_eq_zero.mp h''
  have hinj : Function.Injective (X.w0C b j) := by
    first
    | exact hinjE.comp hinjW
    | (simp only [w0C, LinearMap.coe_comp]; exact hinjE.comp hinjW)
  exact eig_transport Bs.v0.embedding (X.w0C b j) hinj (H.hC j) (H.maps j) (H.rat j) (X.Wp j c) (cf.ev c)
    (H.eig j c)
def heckeRows_of (h2 : X.H2 cr b) (H : X.HeckeRowsC cr b cf) : HeckeRows cf (X.data cr b) where
  hE := H.hEK
  eigE := H.eigE h2
def heckeAll_of (h2 : X.H2 cr b) (hk : X.KForm b) (he : X.EWnorm b) (hn : 0 < X.nP b) (H : X.HeckeRowsC cr b cf)
    (HW : X.HeckeWC b cf) : HeckeAll cf (X.data cr b) where
  toHeckeRows := heckeRows_of h2 H
  hW := HW.hWK
  eigW := HW.eigW hk he hn
end CxData
end Formalism.IndefR.Cx


