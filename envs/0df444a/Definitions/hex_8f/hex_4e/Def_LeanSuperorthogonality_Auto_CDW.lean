-- Prove2me | Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
-- name    : LeanSuperorthogonality_Auto_CDW
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:28:10.114544+00:00
-- url     : https://prove2.me/theorems/8f4e05c0-262b-5c6b-9c58-5672d0a35c91
-- title:
--   CDW
-- statement:
--   Definitions and structural lemmas for CDW, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
namespace Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
def e (x : ℝ) : ℂ := Complex.exp (2 * ↑π * I * x)
def eZ (k : ℤ) (θ : ℝ) : ℂ := e ((k : ℝ) * θ)
def hilbertKernel (N : ℕ) (θ : ℝ) : ℝ :=
  -2 * ∑ n ∈ Finset.Ico 1 N, Real.sin (2 * π * n * θ)
def hilbertKernelL1 (N : ℕ) : ℝ := ∫ θ in (0:ℝ)..1, |hilbertKernel N θ|
variable {α : Type*}
def sqFun {N : ℕ} (f : Fin N → α → ℂ) (x : α) : ℝ := Real.sqrt (∑ n, ‖f n x‖ ^ 2)
def imForm {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) : ℝ :=
  (f i x * conj (f j x)).im
def rowSum {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) : ℝ :=
  (∑ j ∈ Finset.univ.filter (· < i), imForm f j i x)
    + ∑ j ∈ Finset.univ.filter (i < ·), imForm f i j x
def symForm {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) : ℝ :=
  if i < j then imForm f i j x else if j < i then imForm f j i x else 0
def pairingSum {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) : ℝ :=
  symForm f i j x * symForm f k l x + symForm f i k x * symForm f j l x
    + symForm f i l x * symForm f j k x
def Distinct4 {N : ℕ} (i j k l : Fin N) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
instance decidableDistinct4 {N : ℕ} (i j k l : Fin N) : Decidable (Distinct4 i j k l) := by
  unfold Distinct4; infer_instance
def distSum {N : ℕ} (f : Fin N → α → ℂ) (x : α) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if Distinct4 i j k l then symForm f i j x * symForm f k l x else 0
variable [MeasurableSpace α]
structure OrderedSuperorthogonal {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : Prop where
  /-- Each `f_n` lies in `L^4`. -/
  memLp : ∀ n, MemLp (f n) 4 μ
  /-- The first nonalternating pairing `A_{ijkl}` vanishes. -/
  vanishA : ∀ i j k l : Fin N, i < j → j < k → k < l →
    ∫ x, f i x * f j x * conj (f k x) * conj (f l x) ∂μ = 0
  /-- The second nonalternating pairing `B_{ijkl}` vanishes. -/
  vanishB : ∀ i j k l : Fin N, i < j → j < k → k < l →
    ∫ x, f i x * f l x * conj (f j x) * conj (f k x) ∂μ = 0
local instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by norm_num) (by norm_num), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
def bigV {N : ℕ} (f : Fin N → α → ℂ) (x : α) : ℝ := ∑ i, rowSum f i x
def phaseSum {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) : ℂ :=
  ∑ n : Fin N, eZ (n : ℤ) θ * f n x
def signedSum {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) : ℂ :=
  (∑ n ∈ Finset.univ.filter (· < m), f n x) - ∑ n ∈ Finset.univ.filter (m < ·), f n x
def pow4 (μ : Measure α) (g : α → ℂ) : ℝ := ∫ x, ‖g x‖ ^ 4 ∂μ
def nrm4 (μ : Measure α) (g : α → ℂ) : ℝ := pow4 μ g ^ ((1:ℝ)/4)
def pow4S {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : ℝ := ∫ x, sqFun f x ^ 4 ∂μ
def nrmS {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : ℝ := pow4S μ f ^ ((1:ℝ)/4)
def phaseNorms (μ : Measure α) {N : ℕ} (f : Fin N → α → ℂ) : Set ℝ :=
  {t | ∃ c : Fin N → ℂ, (∀ n, ‖c n‖ = 1) ∧ t = nrm4 μ (fun x ↦ ∑ n, c n * f n x)}
def bestConst (μ : Measure α) {N : ℕ} (f : Fin N → α → ℂ) : ℝ := sSup (phaseNorms μ f)
def kernelMoment (N : ℕ) (k : ℤ) : ℂ :=
  ∫ θ in (0:ℝ)..1, ((|hilbertKernel N θ| : ℝ) : ℂ) * eZ k θ
def bilinC {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (n n' : Fin N) : ℂ :=
  ∫ x, ∑ m, f m x * f n x * conj (f m x * f n' x) ∂μ
def phaseFamily {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) : Fin N → α → ℂ :=
  fun i y ↦ eZ (i : ℤ) θ * f i y
def bigVphase {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) : ℝ :=
  bigV (phaseFamily f θ) x
def bigH {N : ℕ} (f : Fin N → α → ℂ) (x : α) : ℝ := ‖∑ n, f n x‖ ^ 2 - sqFun f x ^ 2
def nrm2 (μ : Measure α) (h : α → ℝ) : ℝ := (∫ x, h x ^ 2 ∂μ) ^ ((1:ℝ)/2)
def phaseChange {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ) : Fin N → α → ℂ :=
  fun n y ↦ c n * f n y
structure ExtraCancellation {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : Prop where
  /-- `∫ |f_i|^2 f_j \overline{f_k} = 0` whenever `j ≠ k`. -/
  vanish : ∀ i j k : Fin N, j ≠ k →
    ∫ x, (f i x * conj (f i x)) * (f j x * conj (f k x)) ∂μ = 0
end Auto
end


