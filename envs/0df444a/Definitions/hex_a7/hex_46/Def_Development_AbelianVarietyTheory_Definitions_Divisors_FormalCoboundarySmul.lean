-- Prove2me | Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T12:32:41.863439+00:00
-- url     : https://prove2.me/theorems/a746c30f-d2ec-54f6-a82e-039b0c4c3c4b
-- title:
--   Formal Coboundary Smul
-- statement:
--   Definitions and structural lemmas for Formal Coboundary Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FormalCoboundarySmul.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
namespace GlobalTheory
namespace Katz
section Law
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
def inL (f : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d ⊕ Fin d) R :=
  subst (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) R)) f
def inR (f : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d ⊕ Fin d) R :=
  subst (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R)) f
def at2 (c : MvPowerSeries (Fin d ⊕ Fin d) R) (u v : Fin d → MvPowerSeries τ R) :
    MvPowerSeries τ R := subst (Sum.elim u v) c
def op (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (u v : Fin d → MvPowerSeries τ R) :
    Fin d → MvPowerSeries τ R := fun i => at2 (μ i) u v
def x1 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R := fun i => X (Sum.inl i)
def x2 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R := fun i => X (Sum.inr (Sum.inl i))
def x3 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R := fun i => X (Sum.inr (Sum.inr i))
def cob1 (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (f : MvPowerSeries (Fin d) R) :
    MvPowerSeries (Fin d ⊕ Fin d) R := subst μ f - inL f - inR f
def cob2 (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R :=
  at2 c x2 x3 - at2 c (op μ x1 x2) x3 + at2 c x1 (op μ x2 x3) - at2 c x1 x2
def swap (c : MvPowerSeries (Fin d ⊕ Fin d) R) : MvPowerSeries (Fin d ⊕ Fin d) R :=
  at2 c (fun i => X (Sum.inr i)) (fun i => X (Sum.inl i))
def lin (f : MvPowerSeries (Fin d) R) : Fin d → R := fun i => coeff (Finsupp.single i 1) f
def pull2 (φ : Fin e → MvPowerSeries (Fin d) R) (c : MvPowerSeries (Fin e ⊕ Fin e) R) :
    MvPowerSeries (Fin d ⊕ Fin d) R := at2 c (fun j => inL (φ j)) (fun j => inR (φ j))
def pullLin (φ : Fin e → MvPowerSeries (Fin d) R) (w : Fin e → R) : Fin d → R :=
  fun i => ∑ j, w j * lin (φ j) i
def addLaw (R : Type) [CommRing R] (d : ℕ) : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R :=
  fun i => X (Sum.inl i) + X (Sum.inr i)
structure IsLaw (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) : Prop where
  const : ∀ i, constantCoeff (μ i) = 0
  unit : op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = fun i => X i
  comm : ∀ i, swap (μ i) = μ i
  assoc : op μ (op μ x1 x2) x3 = op μ x1 (op μ x2 x3)
structure IsHom (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) R) (φ : Fin e → MvPowerSeries (Fin d) R) : Prop where
  const : ∀ j, constantCoeff (φ j) = 0
  hom : ∀ j, subst μ (φ j) = pull2 φ (ν j)
def IsCoc (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    Prop := cob2 μ c = 0 ∧ swap c = c
set_option autoImplicit false in
open MvPowerSeries TensorProduct in
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type} in
theorem _root_.GlobalTheory.Katz.formalCoboundary_add {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (h : ∀ i, constantCoeff (μ i) = 0)
    (f g : MvPowerSeries (Fin d) R) :
    _root_.GlobalTheory.Katz.cob1 μ (f + g) =
      _root_.GlobalTheory.Katz.cob1 μ f + _root_.GlobalTheory.Katz.cob1 μ g := by
  have hμ : HasSubst μ := hasSubst_of_constantCoeff_zero h
  have hL : HasSubst (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  have hR : HasSubst (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  simp only [_root_.GlobalTheory.Katz.cob1, _root_.GlobalTheory.Katz.inL,
    _root_.GlobalTheory.Katz.inR, subst_add hμ, subst_add hL, subst_add hR]
  abel
set_option autoImplicit false in
open MvPowerSeries TensorProduct in
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type} in
theorem _root_.GlobalTheory.Katz.formalCoboundary_smul {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (h : ∀ i, constantCoeff (μ i) = 0)
    (r : R) (f : MvPowerSeries (Fin d) R) :
    _root_.GlobalTheory.Katz.cob1 μ (r • f) = r • _root_.GlobalTheory.Katz.cob1 μ f := by
  have hμ : HasSubst μ := hasSubst_of_constantCoeff_zero h
  have hL : HasSubst (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  have hR : HasSubst (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  simp only [_root_.GlobalTheory.Katz.cob1, _root_.GlobalTheory.Katz.inL,
    _root_.GlobalTheory.Katz.inR, subst_smul hμ, subst_smul hL, subst_smul hR, smul_sub]
end Law
section Witt
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ : Type} {d : ℕ}
variable (k) in

abbrev Fr : Type := FractionRing (WittVector p k)
def lift (f : MvPowerSeries σ k) : MvPowerSeries σ (Fr p k) :=
  fun α => algebraMap (WittVector p k) (Fr p k) (WittVector.teichmuller p (coeff α f))
theorem coeff_lift (f : MvPowerSeries σ k) (α : σ →₀ ℕ) : coeff α (lift p f) =
    algebraMap (WittVector p k) (Fr p k) (WittVector.teichmuller p (coeff α f)) := rfl
set_option autoImplicit false in
open MvPowerSeries TensorProduct in
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ : Type} {d : ℕ} in
theorem _root_.GlobalTheory.Katz.constantCoeff_lift {f : MvPowerSeries σ k}
    (h : constantCoeff f = 0) :
    constantCoeff (_root_.GlobalTheory.Katz.lift p f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, _root_.GlobalTheory.Katz.coeff_lift,
    coeff_zero_eq_constantCoeff_apply, h, WittVector.teichmuller_zero, map_zero]
variable (k σ) in

def intBy (c : WittVector p k) : Submodule (WittVector p k) (MvPowerSeries σ (Fr p k)) where
  carrier := {f | ∀ α, ∃ w : WittVector p k, coeff α f = algebraMap _ (Fr p k) (c * w)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {f g} hf hg α := by
    obtain ⟨v, hv⟩ := hf α
    obtain ⟨w, hw⟩ := hg α
    exact ⟨v + w, by rw [map_add, hv, hw, mul_add, map_add]⟩
  smul_mem' r f hf α := by
    obtain ⟨w, hw⟩ := hf α
    refine ⟨r * w, ?_⟩
    change r • coeff α f = _
    rw [hw, Algebra.smul_def, ← map_mul, mul_left_comm]
variable (k σ) in

def quasiInt : Submodule (WittVector p k) (MvPowerSeries σ (Fr p k)) where
  carrier := {f | ∀ α i, ∃ w : WittVector p k, (α i : Fr p k) * coeff α f = algebraMap _ (Fr p k) w}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {f g} hf hg α i := by
    obtain ⟨v, hv⟩ := hf α i
    obtain ⟨w, hw⟩ := hg α i
    exact ⟨v + w, by rw [map_add, mul_add, hv, hw, map_add]⟩
  smul_mem' r f hf α i := by
    obtain ⟨w, hw⟩ := hf α i
    refine ⟨r * w, ?_⟩
    change _ * (r • coeff α f) = _
    rw [Algebra.smul_def, mul_left_comm, hw, ← map_mul]
def Red (f : MvPowerSeries σ (Fr p k)) (g : MvPowerSeries σ k) : Prop :=
  ∀ α, ∃ w : WittVector p k, coeff α f = algebraMap _ (Fr p k) w ∧
    WittVector.constantCoeff w = coeff α g
def RedV (v : Fin d → Fr p k) (w : Fin d → k) : Prop :=
  ∀ i, ∃ a : WittVector p k, v i = algebraMap _ (Fr p k) a ∧ WittVector.constantCoeff a = w i
def quasiLog {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (h : IsLaw μ) :
    Submodule (WittVector p k) (MvPowerSeries (Fin d) (Fr p k)) where
  carrier := {f | f ∈ quasiInt p k (Fin d) ∧ cob1 (fun i => lift p (μ i)) f ∈ intBy p k _ 1}
  zero_mem' := ⟨zero_mem _, by
    have := formalCoboundary_smul (fun i => constantCoeff_lift p (h.const i)) 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]; exact zero_mem _⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, by
    rw [formalCoboundary_add fun i => constantCoeff_lift p (h.const i)]; exact add_mem hf.2 hg.2⟩
  smul_mem' r f hf := ⟨Submodule.smul_mem _ r hf.1, by
    rw [← algebraMap_smul (Fr p k) r f, formalCoboundary_smul fun i => constantCoeff_lift p (h.const i),
      algebraMap_smul]
    exact Submodule.smul_mem _ r hf.2⟩
abbrev Mod {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (h : IsLaw μ) : Type :=
  quasiLog p h ⧸ (intBy p k (Fin d) 1).submoduleOf (quasiLog p h)
end Witt
section Chart
variable {k : Type} [CommRing k] {σ : Type} [Finite σ]
variable (k) in

def evA {A : Type} [CommRing A] [Algebra k A] (x : σ → A) (hx : ∀ i, IsNilpotent (x i)) :
    MvPowerSeries σ k →ₐ[k] A :=
  { (constantCoeff : MvPowerSeries Empty A →+* A).comp
      (substAlgHom (R := k) (a := fun i => (C (x i) : MvPowerSeries Empty A))
        (hasSubst_of_constantCoeff_nilpotent fun i => by simpa using hx i)).toRingHom with
    commutes' := fun r => by
      refine (congrArg (constantCoeff : MvPowerSeries Empty A →+* A) (AlgHom.commutes
        (substAlgHom (R := k) (a := fun i => (C (x i) : MvPowerSeries Empty A))
        (hasSubst_of_constantCoeff_nilpotent fun i => by simpa using hx i)) r)).trans ?_
      rw [MvPowerSeries.algebraMap_apply, constantCoeff_C] }
variable (k) in

def Presents {B : ℕ → Type} [∀ n, CommRing (B n)] [∀ n, Algebra k (B n)] (y : ∀ n, σ → B n)
    (hy : ∀ n i, IsNilpotent (y n i)) : Prop :=
  (∀ n, Function.Surjective (evA k (y n) (hy n))) ∧
    ∀ N : ℕ, ∃ n, ∀ f, evA k (y n) (hy n) f = 0 → ∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0
structure Chart {p : ℕ} (G : PDivGroup p k) (d : ℕ) where

  x : ∀ n, Fin d → G.A n
  nil : ∀ n i, IsNilpotent (x n i)
  res : ∀ n i, G.res n (x (n + 1) i) = x n i
  aug : ∀ n i, Coalgebra.counit (R := k) (x n i) = 0
  presents : Presents k x nil
namespace Chart
variable {p d e : ℕ} {G H : PDivGroup p k} (c : Chart G d)
def ev (n : ℕ) : MvPowerSeries (Fin d) k →ₐ[k] G.A n := evA k (c.x n) (c.nil n)
def x₂ (n : ℕ) : Fin d ⊕ Fin d → G.A n ⊗[k] G.A n :=
  Sum.elim (fun i => c.x n i ⊗ₜ 1) (fun i => 1 ⊗ₜ c.x n i)
set_option autoImplicit false in
open MvPowerSeries TensorProduct in
variable {k : Type} [CommRing k] {σ : Type} [Finite σ] in
variable {p d e : ℕ} {G H : _root_.GlobalTheory.PDivGroup p k} (c : _root_.GlobalTheory.Katz.Chart G d) in
theorem _root_.GlobalTheory.Katz.Chart.nil₂ (n : ℕ) (i : Fin d ⊕ Fin d) :
    IsNilpotent (c.x₂ n i) := by
  rcases i with i | i
  · obtain ⟨m, hm⟩ := c.nil n i
    exact ⟨m, by
      simp only [_root_.GlobalTheory.Katz.Chart.x₂, Sum.elim_inl]
      rw [Algebra.TensorProduct.tmul_pow, hm, one_pow, TensorProduct.zero_tmul]⟩
  · obtain ⟨m, hm⟩ := c.nil n i
    exact ⟨m, by
      simp only [_root_.GlobalTheory.Katz.Chart.x₂, Sum.elim_inr]
      rw [Algebra.TensorProduct.tmul_pow, hm, one_pow, TensorProduct.tmul_zero]⟩
def ev₂ (n : ℕ) : MvPowerSeries (Fin d ⊕ Fin d) k →ₐ[k] G.A n ⊗[k] G.A n :=
  evA k (c.x₂ n) (c.nil₂ n)
def IsLawOf (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) : Prop :=
  ∀ n i, c.ev₂ n (μ i) = Coalgebra.comul (R := k) (c.x n i)
def IsMapOf (c' : Chart H e) (f : G ⟶ H) (φ : Fin e → MvPowerSeries (Fin d) k) : Prop :=
  ∀ n j, c.ev n (φ j) = f.app n (c'.x n j)
end Chart
end Chart
structure IsRigOf {k : Type} [CommRing k] {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k)
    {V : Type} [AddCommGroup V] [Module k V]
    (ρ : MvPowerSeries (Fin d ⊕ Fin d) k × (Fin d → k) →ₗ[k] V) : Prop where
  surj : ∀ v, ∃ c w, IsCoc μ c ∧ ρ (c, w) = v
  ker : ∀ c w, IsCoc μ c → (ρ (c, w) = 0 ↔ ∃ b, c = cob1 μ b ∧ w = lin b)
end Katz
end GlobalTheory


