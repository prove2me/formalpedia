-- Prove2me | Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:23:25.556672+00:00
-- url     : https://prove2.me/theorems/05d301d5-6517-4823-b4de-94218bcd2c33
-- title:
--   Weight Variable Formula
-- statement:
--   Definitions and structural lemmas for Weight Variable Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
section Order
variable {σ : Type}
def WSyn (_ : σ → ℕ) : Type := σ →₀ ℕ
variable {K : Type} [Field K] (m : MonomialOrder.{0,0} σ)
end Order
section Fock
variable {σ : Type} [Fintype σ] {K : Type} [Field K]
def fac (m : σ →₀ ℕ) : ℕ := ∏ v, (m v).factorial
def fock (σ K : Type) [Fintype σ] [Field K] : LinearMap.BilinForm K (MvPolynomial σ K) :=
  (basisMonomials σ K).constr K fun m => (fac m : K) • lcoeff K m
end Fock
section Scale
variable {σ ρ : Type} [Fintype ρ] [DecidableEq ρ] {K : Type} [Field K]
abbrev Deg (w : σ → ρ) (a : ρ → ℕ) (P : MvPolynomial σ K) : Prop :=
  IsWeightedHomogeneous (fun v => (Pi.single (w v) 1 : ρ → ℕ)) P a
end Scale
section Harm
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
def qf (K : Type) [Field K] (i : ι) : MvPolynomial σ K := ∑ b, X (x i b) * X (y i b)
def lp {K : Type} [Field K] (i : ι) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ b, pderiv (x i b) (pderiv (y i b) P)
variable {K : Type} [Field K]
end Harm
section Tensor
open Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
def part (m : S × (Fin n × Fin n) →₀ ℕ) (s : S) : Fin n × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => m (s, v)
def tens (φ : S → Module.End K (MvPolynomial (Fin n × Fin n) K)) :
    Module.End K (MvPolynomial (S × (Fin n × Fin n)) K) :=
  (basisMonomials _ K).constr K fun m => ∏ s, blockEmb K s (φ s (monomial (part m s) 1))
def pev (t : S) (z : S × (Fin n × Fin n) → K) :
    MvPolynomial (S × (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Fin n × Fin n) K :=
  aeval fun v => if v.1 = t then X v.2 else C (z v)
end Tensor
section Irr
open Formalism.GradedWeylDivisibility
variable {n : ℕ}
end Irr
section Core
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
abbrev Row (Ix : Type) (p q : ℕ) : Type := Ix × (Fin p ⊕ Fin q)
abbrev Lt (Ix : Type) (p q n : ℕ) : Type := Row Ix p q × Fin n
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
def cx (i : Fin p) : Fin n := ⟨i, by omega⟩
def cy (j : Fin q) : Fin n := ⟨n - 1 - j, by omega⟩
def val {A : Type} [CommRing A] (g : Ix → Matrix (Fin n) (Fin n) A) : Lt Ix p q n → A := fun ℓ =>
  Sum.elim (fun i => g ℓ.1.1 ℓ.2 (cx h i)) (fun j => (g ℓ.1.1).adjugate (cy h j) ℓ.2) ℓ.1.2
@[simp] theorem val_inl {A : Type} [CommRing A] (g : Ix → Matrix (Fin n) (Fin n) A) (t : Ix) (i : Fin p) (b : Fin n) :
    val h g ((t, Sum.inl i), b) = g t b (cx h i) := rfl
@[simp] theorem val_inr {A : Type} [CommRing A] (g : Ix → Matrix (Fin n) (Fin n) A) (t : Ix) (j : Fin q) (b : Fin n) :
    val h g ((t, Sum.inr j), b) = (g t).adjugate (cy h j) b := rfl
def xl (i : Ix × Fin p × Fin q) (b : Fin n) : Lt Ix p q n := ((i.1, Sum.inl i.2.1), b)
def yl (i : Ix × Fin p × Fin q) (b : Fin n) : Lt Ix p q n := ((i.1, Sum.inr i.2.2), b)
variable {K : Type} [Field K]
abbrev II (Ix : Type) (p q n : ℕ) (K : Type) [Field K] : Ideal (MvPolynomial (Lt Ix p q n) K) :=
  Ideal.span (Set.range (qf (xl (Ix := Ix) (p := p) (q := q) (n := n)) yl K))
variable [DecidableEq Ix]
def shift (ρ ρ' : Row Ix p q) (c : K) : MvPolynomial (Lt Ix p q n) K →ₐ[K] MvPolynomial (Lt Ix p q n) K :=
  aeval fun ℓ => if ℓ.1 = ρ then X ℓ + C c * X (ρ', ℓ.2) else X ℓ
def Inv (P : MvPolynomial (Lt Ix p q n) K) : Prop :=
  (∀ t (i i' : Fin p), i' < i → ∀ c : K, shift (t, Sum.inl i) (t, Sum.inl i') c P = P) ∧
  (∀ t (i i' : Fin q), i' < i → ∀ c : K, shift (t, Sum.inr i) (t, Sum.inr i') c P = P)
def mu (a : Row Ix p q → ℕ) (t : Ix) (k : Fin n) : ℕ :=
  (∑ i, if cx h i = k then a (t, Sum.inl i) else 0) + ∑ j, if k ≠ cy h j then a (t, Sum.inr j) else 0
variable [Fintype Ix]
end Core
section Act
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
def mat (g : Ix → GL (Fin n) K) (ρ : Row Ix p q) : Matrix (Fin n) (Fin n) K :=
  Sum.elim (fun _ => (g ρ.1 : Matrix (Fin n) (Fin n) K)ᵀ) (fun _ => (((g ρ.1)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ρ.2
def act (g : Ix → GL (Fin n) K) : MvPolynomial (Lt Ix p q n) K →ₐ[K] MvPolynomial (Lt Ix p q n) K :=
  aeval fun ℓ => ∑ j, C (mat g ℓ.1 ℓ.2 j) * X (ℓ.1, j)
end Act
section Inj
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
def xm (p q n : ℕ) (K : Type) [Field K] (t : Ix) : Matrix (Fin n) (Fin n) (MvPolynomial (Lt Ix p q n) K) :=
  Matrix.of fun b k => if hk : (k : ℕ) < p then X ((t, Sum.inl ⟨k, hk⟩), b) else if b = k then 1 else 0
def ym (p q n : ℕ) (K : Type) [Field K] (t : Ix) : Matrix (Fin n) (Fin n) (MvPolynomial (Lt Ix p q n) K) :=
  Matrix.of fun k b => if hk : n - 1 - k < q then X ((t, Sum.inr ⟨n - 1 - k, hk⟩), b) else if k = b then 1 else 0
def wm (p q n : ℕ) (K : Type) [Field K] (t : Ix) : Matrix (Fin n) (Fin n) (MvPolynomial (Lt Ix p q n) K) :=
  Matrix.of fun i k => if (k : ℕ) < p then (if i = k then 1 else 0) else (ym p q n K t * xm p q n K t) i k
def th (K : Type) [Field K] : Lt Ix p q n → MvPolynomial (Lt Ix p q n) K := fun ℓ =>
  Sum.elim (fun _ => X ℓ) (fun j => (wm p q n K ℓ.1.1 * (xm p q n K ℓ.1.1).adjugate) (cy h j) ℓ.2) ℓ.1.2
def wt (ℓ : Lt Ix p q n) : ℕ :=
  Sum.elim (fun i : Fin p => n ^ 2 + 2 * ℓ.2 * i - ℓ.2 ^ 2) (fun j : Fin q => 2 * ℓ.2 * (j + 1)) ℓ.1.2
def lead (i : Ix × Fin p × Fin q) : Fin n := ⟨i.2.1 + i.2.2 + 1, by omega⟩
end Inj
section Surj
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
def gshift (ρ ρ' : Row Ix p q) : MvPolynomial (Lt Ix p q n) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Lt Ix p q n) ℚ) :=
  aeval fun ℓ => if ℓ.1 = ρ then Polynomial.C (X ℓ) + Polynomial.X * Polynomial.C (X (ρ', ℓ.2)) else Polynomial.C (X ℓ)
def res (t : Ix) (a : Row Ix p q → ℕ) : Row Ix p q → ℕ := fun r => if r.1 = t then a r else 0
def NN (K : Type) [Field K] (t : Ix) (a : Row Ix p q → ℕ) : Submodule K (MvPolynomial (Fin n × Fin n) K) where
  carrier := {f | ∃ P : MvPolynomial (Lt Ix p q n) K, Deg Prod.fst (res t a) P ∧ Inv P ∧
    aeval (val h (gen K n)) P = blockEmb K t f}
  add_mem' := by
    rintro _ _ ⟨P, h1, h2, h3⟩ ⟨Q, k1, k2, k3⟩
    exact ⟨P + Q, h1.add k1, ⟨fun t i j hij c => by rw [map_add, h2.1 t i j hij, k2.1 t i j hij],
      fun t i j hij c => by rw [map_add, h2.2 t i j hij, k2.2 t i j hij]⟩, by rw [map_add, map_add, h3, k3]⟩
  zero_mem' := ⟨0, isWeightedHomogeneous_zero _ _ _, ⟨fun _ _ _ _ _ => map_zero _, fun _ _ _ _ _ => map_zero _⟩, by simp⟩
  smul_mem' := by
    rintro c _ ⟨P, h1, h2, h3⟩
    exact ⟨c • P, (weightedHomogeneousSubmodule K _ _).smul_mem c h1,
      ⟨fun t i j hij c => by rw [map_smul, h2.1 t i j hij], fun t i j hij c => by rw [map_smul, h2.2 t i j hij]⟩,
      by rw [map_smul, map_smul, h3]⟩
def dd (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K := (Matrix.of fun a s => X (a, s)).det
end Surj
section Main
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
theorem rt0_conj_neg_ne_zero (H : Host E) : starRingEnd ℂ H.rt0 = -H.rt0 ∧ H.rt0 ≠ 0 := by
  have h1 := H.sqrt_neg_disc_sq
  have hd : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
    neg_zero] at hre him
  have h0 : H.rt0.re = 0 := by
    by_contra h
    have : H.rt0.im = 0 := by
      have : H.rt0.re * H.rt0.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h
    rw [this] at hre
    nlinarith [mul_self_nonneg H.rt0.re]
  refine ⟨Complex.ext (by simp [h0]) (by simp), fun e => ?_⟩
  rw [e] at hre
  simp at hre
  exact H.d_prime.ne_zero hre
theorem not_psi_conj {τ : E →+* ℂ} (hτ : InPsi H τ) : ¬ InPsi H (ComplexEmbedding.conjugate τ) := by
  intro h2
  simp only [InPsi, ComplexEmbedding.conjugate_coe_eq] at hτ h2
  rw [hτ, (rt0_conj_neg_ne_zero H).1] at h2
  exact (rt0_conj_neg_ne_zero H).2 (by linear_combination (-1 / 2 : ℂ) * h2)
include he
theorem psi_pl (t : Ix) : InPsi H (pl t) := (he.2 _).2 ⟨t, rfl⟩
theorem mult_pl (t : Ix) : Dw.mult (pl t) = Dw.p := if_pos (psi_pl he t)
theorem mult_conj (t : Ix) : Dw.mult (ComplexEmbedding.conjugate (pl t)) = Dw.q := if_neg (not_psi_conj (psi_pl he t))
omit he in

def fw (he : IsEnum H pl) : Lt Ix Dw.p Dw.q n → LtN Dw n := fun ℓ =>
  Sum.elim (fun i => ⟨pl ℓ.1.1, Fin.cast (mult_pl Dw he _).symm i, ℓ.2⟩)
    (fun j => ⟨ComplexEmbedding.conjugate (pl ℓ.1.1), Fin.cast (mult_conj Dw he _).symm j, ℓ.2⟩) ℓ.1.2
variable {K : Type} [Field K]
omit he in

def aa (pl : Ix → (E →+* ℂ)) (a : (E →+* ℂ) × ℕ → ℕ) : Row Ix Dw.p Dw.q → ℕ := fun ρ =>
  Sum.elim (fun i : Fin Dw.p => a (pl ρ.1, i)) (fun j : Fin Dw.q => a (ComplexEmbedding.conjugate (pl ρ.1), j)) ρ.2
end Main
end GlobalTheory.WeightOrderLemmas


