-- Prove2me | Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
-- name    : LeanSuperorthogonality_Auto_GWZ
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:55:01.963687+00:00
-- url     : https://prove2.me/theorems/d1bd4d7b-2186-5985-8311-57b7c9e0f7fc
-- title:
--   GWZ
-- statement:
--   Definitions and structural lemmas for GWZ, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
namespace Auto
open EuclideanSpace
def det3 (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1)
    - u 1 * (v 0 * w 2 - v 2 * w 0)
    + u 2 * (v 0 * w 1 - v 1 * w 0)
@[simp] lemma det3_self_fst_snd (u w : EuclideanSpace ℝ (Fin 3)) : det3 u u w = 0 := by
  simp only [det3]
  ring
@[simp] lemma det3_self_fst_trd (u v : EuclideanSpace ℝ (Fin 3)) : det3 u v u = 0 := by
  simp only [det3]
  ring
def conePt (r t ε : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r, r * t, r * (t ^ 2 + ε)]
def D3 (t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  det3 !₂[1, t₁, t₁ ^ 2 + ε₁] !₂[1, t₂, t₂ ^ 2 + ε₂] !₂[1, t₃, t₃ ^ 2 + ε₃]
def Phi (r t u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r, r * t, r * t ^ 2 + u]
def Qform (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ := ξ 0 * ξ 2 - ξ 1 ^ 2
section Caps
open scoped Pointwise
def capSector (w : ℝ) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | ∃ r t u, 1 ≤ r ∧ r ≤ 2 ∧ t ∈ I ∧ |u| ≤ w ^ 2 ∧ ξ = Phi r t u}
end Caps
def capInterval (w t : ℝ) : Set ℝ := Set.Icc (t - w / 2) (t + w / 2)
def Eband (D : ℝ) (s : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | (1 / 8) * D ^ 2 * 4 ^ s ≤ -Qform ξ ∧ -Qform ξ ≤ 20 * D ^ 2 * 4 ^ s}
section Bands
open scoped Pointwise
end Bands
section FourierSupport
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
def schwartzMul (a b : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := SchwartzMap.pairing (mul ℂ ℂ) a b
end FourierSupport
section Sectors
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
def coneSector (a h : ℝ) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | ∃ r t ε, a ≤ r ∧ t ∈ I ∧ |ε| ≤ h ^ 2 ∧ ξ = conePt r t ε}
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}
end Sectors
section ExtraCancel
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
end ExtraCancel
def eta (x : ℝ) : ℝ := Real.smoothTransition (4 - x ^ 2)
lemma eta_eq_one {x : ℝ} (hx : x ^ 2 ≤ 3) : eta x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma eta_eq_zero {x : ℝ} (hx : 4 ≤ x ^ 2) : eta x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma contDiff_eta {n : ℕ∞} : ContDiff ℝ (n : ℕ∞) eta :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
def chi (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1)
lemma chi_eq_zero {x : ℝ} (hx : x ≤ 1 / 4) : chi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma contDiff_chi {n : ℕ∞} : ContDiff ℝ (n : ℕ∞) chi :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
def psi (x : ℝ) : ℝ := chi x * (eta x - eta (2 * x))
lemma contDiff_psi {n : ℕ∞} : ContDiff ℝ (n : ℕ∞) psi :=
  contDiff_chi.mul (contDiff_eta.sub (contDiff_eta.comp (by fun_prop)))
lemma eta_sub_eta_two_eq_zero {x : ℝ} (hx : |x| ≤ 1 / 2) : eta x - eta (2 * x) = 0 := by
  have h1 : x ^ 2 ≤ 3 := by nlinarith [abs_le.mp hx, sq_abs x, abs_nonneg x]
  have h2 : (2 * x) ^ 2 ≤ 3 := by nlinarith [abs_le.mp hx, sq_abs x, abs_nonneg x]
  rw [eta_eq_one h1, eta_eq_one h2, sub_self]
lemma psi_eq_zero_of_lt_half {x : ℝ} (hx : x < 1 / 2) : psi x = 0 := by
  rcases le_or_gt x (1 / 4) with hle | hgt
  · rw [psi, chi_eq_zero hle, zero_mul]
  · rw [psi, eta_sub_eta_two_eq_zero (by rw [abs_le]; constructor <;> linarith), mul_zero]
lemma psi_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : psi x = 0 := by
  have h1 : (4:ℝ) ≤ x ^ 2 := by nlinarith
  have h2 : (4:ℝ) ≤ (2 * x) ^ 2 := by nlinarith
  rw [psi, eta_eq_zero h1, eta_eq_zero h2, sub_self, mul_zero]
theorem support_psi_subset : Function.support psi ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra hcon
    exact hx (psi_eq_zero_of_lt_half (lt_of_not_ge hcon))
  · by_contra hcon
    exact hx (psi_eq_zero_of_two_le (le_of_not_ge hcon))
section Kernel
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
def psiScaledFun (s : ℕ) (x : ℝ) : ℂ := (psi (((2:ℝ)⁻¹) ^ s * x) : ℂ)
lemma contDiff_psiScaledFun (s : ℕ) : ContDiff ℝ ∞ (psiScaledFun s) := by
  have h : ContDiff ℝ ∞ fun x : ℝ ↦ psi (((2:ℝ)⁻¹) ^ s * x) :=
    contDiff_psi.comp (by fun_prop)
  exact Complex.ofRealCLM.contDiff.comp h
lemma support_psiScaledFun (s : ℕ) :
    Function.support (psiScaledFun s) ⊆ Set.Icc ((2:ℝ) ^ s / 2) (2 ^ s * 2) := by
  intro x hx
  have hpow : (0:ℝ) < (2:ℝ) ^ s := by positivity
  have hne : psi (((2:ℝ)⁻¹) ^ s * x) ≠ 0 := by
    intro hc
    exact hx (by rw [psiScaledFun, hc, Complex.ofReal_zero])
  obtain ⟨h1, h2⟩ := support_psi_subset hne
  have hinv : ((2:ℝ)⁻¹) ^ s = ((2:ℝ) ^ s)⁻¹ := by rw [inv_pow]
  rw [hinv] at h1 h2
  have hne0 : ((2:ℝ) ^ s) ≠ 0 := ne_of_gt hpow
  constructor
  · have hm := mul_le_mul_of_nonneg_left h1 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul] at hm
    linarith
  · have hm := mul_le_mul_of_nonneg_left h2 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul] at hm
    linarith
lemma hasCompactSupport_psiScaledFun (s : ℕ) : HasCompactSupport (psiScaledFun s) := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a := (2:ℝ) ^ s / 2) (b := (2:ℝ) ^ s * 2)) fun x hx ↦ ?_
  by_contra hc
  exact hx (support_psiScaledFun s hc)
def psiScaled (s : ℕ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_psiScaledFun s).toSchwartzMap (contDiff_psiScaledFun s)
def psiPer (s : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (psiScaled s)
def Kker (s : ℕ) (θ : ℝ) : ℂ := ∑' n : ℤ, (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ n θ
section Identity42
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
def bigU {M : ℕ} (f : Fin M → α → ℂ) (s : ℕ) (x : α) : ℂ :=
  ∑ i : Fin M, ∑ j : Fin M,
    (psi (((2:ℝ)⁻¹) ^ s * ((j : ℤ) - (i : ℤ))) : ℂ) * (f i x * conj (f j x))
section Integrability
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
end Integrability
end Identity42
def psiL1 : ℝ := (∫⁻ y, ‖psiPer 0 y‖ₑ).toReal
def KkerL1 (s : ℕ) : ℝ := ∫ θ in (0:ℝ)..1, ‖Kker s θ‖
end Kernel
section Lemma42
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
end Lemma42
section Scales
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
end Scales
section FullSum
open scoped ComplexConjugate
variable {α : Type*}
def bigUfull {M : ℕ} (f : Fin M → α → ℂ) (x : α) : ℂ :=
  ∑ i : Fin M, ∑ j : Fin M, (if i < j then f i x * conj (f j x) else 0)
end FullSum
section AlmostOrthogonal
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
end AlmostOrthogonal
section OneClass
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
end OneClass
section Residues
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
def classSize (N r : ℕ) : ℕ := (N + 10 - r) / 11
def padSchwartz {N : ℕ} (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (j : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  if h : j < N then f ⟨j, h⟩ else 0
end Residues
section Theorem14
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
noncomputable def cdwConst : ℝ := (1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2) ^ ((1:ℝ) / 4)
end Theorem14
end Auto
end


