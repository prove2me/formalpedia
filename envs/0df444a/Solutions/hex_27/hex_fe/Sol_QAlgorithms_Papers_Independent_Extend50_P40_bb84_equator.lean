-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.bb84_equator
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-13T02:10:39.206596+00:00
-- url     : https://prove2.me/submissions/7e84533f-b4ea-4e96-8297-22b9c5be1ba4

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
namespace BB84Proof
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev BMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The channel's finite Kraus representation supplies complex linearity. -/
def asLinear (T : QMat → BMat) (hT : IsChannel T) : QMat →ₗ[ℂ] BMat where
  toFun := T
  map_add' := by
    intro A B
    obtain ⟨m,K,hK,hTK⟩ := hT
    simp_rw [hTK]
    simp [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    obtain ⟨m,K,hK,hTK⟩ := hT
    simp_rw [hTK]
    simp [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

def rightLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceRight
  map_add' := by intros; ext i j; simp [traceRight, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceRight]; ring

def leftLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceLeft
  map_add' := by intros; ext i j; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceLeft]; ring

def depolLinear (eta : ℝ) : QMat →ₗ[ℂ] QMat where
  toFun := depol eta
  map_add' := by intros; ext i j; simp [depol, Matrix.trace_add, mul_add, add_smul, smul_add]; ring
  map_smul' := by intros; ext i j; simp [depol, Matrix.trace_smul, smul_smul]; ring

/-- Equation (37), in the registered computational basis. -/
def rho (theta : ℝ) : QMat :=
  !![(1/2:ℂ), (Real.cos theta : ℂ)/2 - (Real.sin theta : ℂ)*Complex.I/2;
     (Real.cos theta : ℂ)/2 + (Real.sin theta : ℂ)*Complex.I/2, (1/2:ℂ)]

theorem equator_density (theta : ℝ) : pureDensity (equator theta)=rho theta := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2=(1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he : Complex.exp (Complex.I*(theta:ℂ))=(Real.cos theta:ℂ)+(Real.sin theta:ℂ)*Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hn : (Real.cos theta:ℂ)^2+(Real.sin theta:ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq theta
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equator, pureDensity, rho, he, div_eq_mul_inv,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf
  all_goals simp only [hs, Complex.I_sq]
  all_goals ring_nf
  all_goals linear_combination (1/2:ℂ)*hn

/-- The four test projectors determine the entire equatorial operator plane. -/
theorem rho_span (theta : ℝ) :
    rho theta = (1/2:ℂ) • (rho 0 + rho Real.pi) +
      ((Real.cos theta:ℂ)/2) • (rho 0 - rho Real.pi) +
      ((Real.sin theta:ℂ)/2) • (rho (Real.pi/2) - rho (3*Real.pi/2)) := by
  have ht : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, ht, Real.cos_add, Real.sin_add, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- Agreement on both conjugate basis pairs extends by complex linearity. -/
theorem extend (M N : QMat →ₗ[ℂ] QMat)
    (h : ∀ theta ∈ ({0, Real.pi/2, Real.pi, 3*Real.pi/2} : Set ℝ),
      M (pureDensity (equator theta))=N (pureDensity (equator theta))) :
    ∀ theta : ℝ, M (pureDensity (equator theta))=N (pureDensity (equator theta)) := by
  have h0 := h 0 (by simp)
  have h1 := h (Real.pi/2) (by simp)
  have h2 := h Real.pi (by simp)
  have h3 := h (3*Real.pi/2) (by simp)
  simp only [equator_density] at h0 h1 h2 h3
  intro theta
  rw [equator_density, rho_span]
  simp only [map_add, map_sub, map_smul, h0, h1, h2, h3]

end BB84Proof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P40
open scoped Matrix ComplexConjugate

theorem solution (T : Superop (Fin 2) (Fin 2 × Fin 2)) (hT : IsChannel T) (etaA etaB : ℝ)
    (h : ∀ theta ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ),
      traceRight (T (pureDensity (equator theta))) = depol etaA (pureDensity (equator theta)) ∧
      traceLeft (T (pureDensity (equator theta))) = depol etaB (pureDensity (equator theta))) :
    ∀ theta : ℝ,
      traceRight (T (pureDensity (equator theta))) = depol etaA (pureDensity (equator theta)) ∧
      traceLeft (T (pureDensity (equator theta))) = depol etaB (pureDensity (equator theta)) := by
  have hA := BB84Proof.extend
    (BB84Proof.rightLinear.comp (BB84Proof.asLinear T hT)) (BB84Proof.depolLinear etaA)
    (fun theta ht => (h theta ht).1)
  have hB := BB84Proof.extend
    (BB84Proof.leftLinear.comp (BB84Proof.asLinear T hT)) (BB84Proof.depolLinear etaB)
    (fun theta ht => (h theta ht).2)
  exact fun theta => ⟨hA theta, hB theta⟩
