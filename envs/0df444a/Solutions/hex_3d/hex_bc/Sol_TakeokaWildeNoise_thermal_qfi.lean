-- Prove2me | solution 1 for TakeokaWildeNoise.thermal_qfi
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T12:37:46.049834+00:00
-- url     : https://prove2.me/submissions/de9436c0-dbc5-4e4c-88ca-b80b627608ed

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

noncomputable section
open TakeokaWildeNoise
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexConjugate

namespace Thermal99
abbrev H := Hilbert ℕ
abbrev B := HilbertBasis ℕ ℂ H
def std : B := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
def e (k : ℕ) : H := lp.single 2 k (1 : ℂ)
lemma std_eq (k : ℕ) : std k = e k := by
  rw [← std.repr_symm_single]
  rfl

def D (p : ℕ → ℝ) : Matrix ℕ ℕ ℂ := fun i j => if i = j then (p i : ℂ) else 0

lemma action (p : ℕ → ℝ) (v : ℕ → ℂ) (k : ℕ) :
    matApply (D p) v k = (p k : ℂ) * v k := by
  simp [matApply, D, ite_mul]

lemma eig (p : ℕ → ℝ) : IsEigenbasis (D p) std p := by
  intro i
  funext k
  rw [action, std_eq]
  by_cases h : k = i <;> simp [e, lp.single_apply, h]

lemma support {p l : ℕ → ℝ} {b : B} (hb : IsEigenbasis (D p) b l)
    (i k : ℕ) (hn : b i k ≠ 0) : p k = l i := by
  have h := congrFun (hb i) k
  rw [action] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ hn h)

lemma row (b : B) (k j : ℕ) :
    HasSum (fun i => b i k * conj (b i j)) (if k = j then (1 : ℂ) else 0) := by
  simpa [e, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply,
    lp.single_apply, Pi.single_apply, eq_comm] using b.hasSum_inner_mul_inner (e k) (e j)

lemma spec {p l : ℕ → ℝ} {b : B} (hb : IsEigenbasis (D p) b l) (f : ℝ → ℝ) :
    specMat b (fun i => (f (l i) : ℂ)) = D (fun k => f (p k)) := by
  funext k j
  unfold specMat D
  calc
    _ = ∑' i, (f (p k) : ℂ) * (b i k * conj (b i j)) := by
      apply tsum_congr
      intro i
      by_cases h : b i k = 0
      · simp [h]
      · rw [support hb i k h, mul_assoc]
    _ = _ := by rw [tsum_mul_left, (row b k j).tsum_eq]; simp [mul_ite]

lemma calcDiag (p : ℕ → ℝ) (f : ℝ → ℝ) :
    matFun f (D p) = D (fun k => f (p k)) := by
  have ex : ∃ q : B × (ℕ → ℝ), IsEigenbasis (D p) q.1 q.2 := ⟨(std,p), eig p⟩
  rw [matFun, dif_pos ex]
  exact spec (Classical.choose_spec ex) f

lemma mulD (p q : ℕ → ℝ) :
    matMul (D p) (D q) = D (fun k => p k * q k) := by
  funext k j
  unfold matMul
  rw [tsum_eq_single k]
  · simp [D, mul_ite]
  · intro i hi
    simp [D, Ne.symm hi]

def w (b : B) (i k : ℕ) := ENNReal.ofReal (‖b i k‖ ^ 2)

lemma mass (c : ℕ → ℂ) (h : HasSum (fun i => c i * conj (c i)) 1) :
    ∑' i, ENNReal.ofReal (‖c i‖ ^ 2) = 1 := by
  have hr : HasSum (fun i => ‖c i‖ ^ 2) 1 := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.one_re] using Complex.hasSum_re h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hr.summable, hr.tsum_eq]
  simp

lemma left (b : B) (i : ℕ) : ∑' k, w b i k = 1 := by
  apply mass (fun k => b i k)
  have h := lp.hasSum_inner (𝕜 := ℂ) (b i) (b i)
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i] at h
  simpa only [RCLike.inner_apply, RCLike.ofReal_one, one_pow] using h

lemma right (b : B) (k : ℕ) : ∑' i, w b i k = 1 := by
  apply mass (fun i => b i k)
  simpa using row b k k

lemma invariant {p l : ℕ → ℝ} {b : B} (hb : IsEigenbasis (D p) b l) (f : ℝ → ℝ) :
    ∑' i, ENNReal.ofReal (f (l i)) = ∑' k, ENNReal.ofReal (f (p k)) := by
  calc
    _ = ∑' i, ∑' k, ENNReal.ofReal (f (l i)) * w b i k := by
      simp_rw [ENNReal.tsum_mul_left, left, mul_one]
    _ = ∑' k, ∑' i, ENNReal.ofReal (f (p k)) * w b i k := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun k => tsum_congr fun i => ?_
      by_cases h : b i k = 0
      · simp [w, h]
      · rw [support hb i k h]
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, right, mul_one]

lemma traceD (p : ℕ → ℝ) (f : ℝ → ℝ) :
    traceFun f (D p) = ∑' k, ENNReal.ofReal (f (p k)) := by
  unfold traceFun
  apply le_antisymm
  · exact iInf_le_of_le std (iInf_le_of_le p (iInf_le _ (eig p)))
  · exact le_iInf fun b => le_iInf fun l => le_iInf fun hb => (invariant hb f).ge

def P (N : ℝ) (k : ℕ) : ℝ := N ^ k / (N + 1) ^ (k + 1)
lemma thermalD (N : ℝ) : thermal N = D (P N) := by
  funext i j
  by_cases h : i = j <;> simp [thermal, D, P, h]

lemma rootPow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
    pow_mul, Real.sq_sqrt hx]

lemma term (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    Real.sqrt (Real.sqrt (P x k) * P y k * Real.sqrt (P x k)) =
      (Real.sqrt (x*y) / Real.sqrt ((x+1)*(y+1))) ^ k / Real.sqrt ((x+1)*(y+1)) := by
  have hp : 0 ≤ P x k := by unfold P; positivity
  rw [mul_right_comm, ← sq, Real.sq_sqrt hp]
  unfold P
  rw [div_mul_div_comm, ← mul_pow, ← mul_pow, Real.sqrt_div (by positivity),
    rootPow _ (by positivity), rootPow _ (by positivity), div_pow, pow_succ, div_div]

lemma geo (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) :
    (∑' k : ℕ, ENNReal.ofReal ((b / a) ^ k / a)).toReal = (a - b)⁻¹ := by
  have ha := hb.trans_lt hba
  have h := (hasSum_geometric_of_lt_one (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr hba)).div_const a
  have he : (1 - b / a)⁻¹ / a = (a - b)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h.summable, h.tsum_eq,
    he, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hba.le))]

end Thermal99
open Thermal99

theorem thermalFormula (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    fidelity (thermal N₁) (thermal N₂) =
      ((Real.sqrt ((N₁ + 1) * (N₂ + 1)) - Real.sqrt (N₁ * N₂)) ^ 2)⁻¹ := by
  have lt : Real.sqrt (N₁ * N₂) < Real.sqrt ((N₁+1)*(N₂+1)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [thermalD, thermalD, fidelity, calcDiag, mulD, mulD, traceD]
  simp_rw [term N₁ N₂ hN₁ hN₂]
  rw [geo _ _ (Real.sqrt_nonneg _) lt, inv_pow]

open Filter Topology
namespace ThermalQ
def A (x y : ℝ) := Real.sqrt ((x+1)*(y+1))
def C (x y : ℝ) := Real.sqrt (x*y)
def denom (x y : ℝ) :=
  (A x y - C x y) * (A x y - C x y + 1) * (2*x*y+x+y+2*A x y*C x y)

lemma rationalize (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 - Real.sqrt (fidelity (thermal x) (thermal y))) * denom x y = (y-x)^2 := by
  have ha : A x y ^ 2 = (x+1)*(y+1) := Real.sq_sqrt (by positivity)
  have hc : C x y ^ 2 = x*y := Real.sq_sqrt (by positivity)
  have hd : 0 < A x y - C x y :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  rw [thermalFormula x y hx.le hy.le, Real.sqrt_inv]
  change (1 - (Real.sqrt ((A x y - C x y)^2))⁻¹) * _ = _
  rw [Real.sqrt_sq hd.le]
  have fact : (A x y - C x y - 1) * (A x y - C x y + 1) =
      (2*x*y+x+y-2*A x y*C x y) := by nlinarith
  unfold denom
  change (1 - (A x y - C x y)⁻¹) * _ = _
  rw [← mul_assoc, ← mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hd.ne', fact]
  calc
    _ = (2*x*y+x+y)^2 - 4*(A x y)^2*(C x y)^2 := by ring
    _ = _ := by rw [ha, hc]; ring

lemma diagonal (x : ℝ) (hx : 0 < x) : denom x x = 8*x*(x+1) := by
  unfold denom A C
  rw [← sq, Real.sqrt_sq (by positivity), ← sq x, Real.sqrt_sq hx.le]
  ring

end ThermalQ
open ThermalQ

theorem solution (N : ℝ) (hN : 0 < N) : HasQFI thermal N (1 / (N * (N + 1))) := by
  let f : ℝ → ℝ := fun δ => denom N (N+δ)
  have hc : Continuous f := by unfold f denom A C; fun_prop
  have h0 : f 0 = 8*N*(N+1) := by simp only [f, add_zero, diagonal N hN]
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 (8*N*(N+1))) := by
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht' := (tendsto_const_nhds (x := (8 : ℝ))).div ht (by positivity)
  rw [show 8 / (8*N*(N+1)) = 1 / (N*(N+1)) by field_simp] at ht'
  unfold HasQFI
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show -N < (0 : ℝ) by linarith))] with δ hδ hl
  change δ ≠ (0 : ℝ) at hδ
  change -N < δ at hl
  have h := rationalize N (N+δ) hN (by linarith)
  rw [add_sub_cancel_left] at h
  have hn : f δ ≠ 0 := by
    intro he
    change denom N (N+δ) = 0 at he
    rw [he, mul_zero] at h
    exact (pow_ne_zero 2 hδ) h.symm
  change 8 / f δ = _
  apply (div_eq_div_iff hn (pow_ne_zero 2 hδ)).mpr
  rw [mul_assoc, show _ * f δ = δ^2 from h]

end
