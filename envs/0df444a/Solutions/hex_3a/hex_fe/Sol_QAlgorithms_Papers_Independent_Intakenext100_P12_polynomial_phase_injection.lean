-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.polynomial_phase_injection
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T12:42:58.784491+00:00
-- url     : https://prove2.me/submissions/e1da2c75-3617-49b1-88db-c9dddc10974a

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12

namespace FeedForward
open Polynomial

theorem deg (p : ℝ[X]) (h : p.natDegree ≤ 3) (a : ℝ) :
    (p - p.comp (X + C a)).natDegree ≤ 2 := by
  let q := p.comp (X + C a)
  have hq : q.natDegree = p.natDegree := by simp [q,natDegree_comp]
  have hl : q.leadingCoeff = p.leadingCoeff := by
    unfold q
    rw [leadingCoeff_comp (by simp), (monic_X_add_C a).leadingCoeff, one_pow, mul_one]
  change (p-q).natDegree ≤ 2
  have hsub := natDegree_sub_le p q
  by_contra ht
  have hp : p.natDegree = 3 := by omega
  have he : (p-q).natDegree = p.natDegree := by omega
  have hz : (p-q).leadingCoeff = 0 := by
    unfold leadingCoeff at *
    rw [hq] at hl
    rw [he, coeff_sub, hl, sub_self]
  rw [leadingCoeff_eq_zero.mp hz, natDegree_zero] at ht
  omega

theorem momentum (p : ℝ[X]) (ψ : ℝ → ℂ) (q : ℝ) (hd : DifferentiableAt ℝ ψ q) :
    conj (cisPhase (p.eval q)) *
        (-Complex.I * deriv (fun x => cisPhase (p.eval x) * ψ x) q) =
      -Complex.I * deriv ψ q + ((p.derivative.eval q : ℝ) : ℂ) * ψ q := by
  have hn : conj (cisPhase (p.eval q)) * cisPhase (p.eval q) = 1 := by
    unfold cisPhase
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h := (((p.hasDerivAt q).ofReal_comp.const_mul Complex.I).cexp.mul hd.hasDerivAt).deriv
  unfold cisPhase at *
  rw [Pi.mul_def] at h
  rw [h]
  generalize Complex.exp (Complex.I * ((p.eval q : ℝ) : ℂ)) = z at *
  linear_combination (-Complex.I * deriv ψ q + ((p.derivative.eval q : ℝ) : ℂ) * ψ q) * hn -
      conj z * z * ((p.derivative.eval q : ℝ) : ℂ) * ψ q * Complex.I_sq

theorem squeeze (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (ψ : ℝ → ℂ) :
    squeezeWave ((g / h) ^ (-(1 : ℝ) / 3))
        (cubicWave h (squeezeWave ((g / h) ^ ((1 : ℝ) / 3)) ψ)) = cubicWave g ψ := by
  let r := (g / h) ^ ((1 : ℝ)/3)
  have hr : 0 < r := by unfold r; positivity
  have hc : r ^ 3 = g / h := by
    simpa [r,one_div] using Real.rpow_inv_natCast_pow (x := g/h) (n := 3) (by positivity) (by decide)
  rw [neg_div, Real.rpow_neg (by positivity)]
  funext q
  change squeezeWave r⁻¹ (cubicWave h (squeezeWave r ψ)) q = _
  unfold squeezeWave cubicWave
  dsimp only
  rw [Real.sqrt_inv, Complex.ofReal_inv, inv_inv, div_inv_eq_mul,
    mul_div_cancel_right₀ _ hr.ne', mul_pow, hc,
    show h * (q^3 * (g/h)) = g * q^3 by field_simp]
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  field_simp
end FeedForward

theorem solution (phi : Polynomial ℝ) :
    (∀ (a : ℝ) (psi : ℝ → ℂ), MemLp psi 2 volume → ∀ q : ℝ,
      injectionPositionFiber (injectionInverseSum (injectionJointWave phi psi)) a q =
        cisPhase (phi.eval (q + a)) * psi q) ∧
    (∀ (a : ℝ) (psi : ℝ → ℂ), MemLp psi 2 volume → ∀ q : ℝ,
      phaseCorrection phi a q *
        injectionPositionFiber (injectionInverseSum (injectionJointWave phi psi)) a q =
        cisPhase (phi.eval q) * psi q) ∧
    (phi.natDegree ≤ 3 → ∀ a : ℝ, (phi - phi.comp (Polynomial.X + Polynomial.C a)).natDegree ≤ 2) ∧
    (phi.natDegree ≤ 3 → ∀ a : ℝ, ∃ A B : ℝ, ∀ q : ℝ,
      (phi - phi.comp (Polynomial.X + Polynomial.C a)).derivative.eval q = A * q + B) ∧
    (∀ a q : ℝ, ∀ psi : ℝ → ℂ, MemLp psi 2 volume → DifferentiableAt ℝ psi q →
      conj (phaseCorrection phi a q) *
        (-Complex.I * deriv (fun x => phaseCorrection phi a x * psi x) q) =
      -Complex.I * deriv psi q +
        (((phi - phi.comp (Polynomial.X + Polynomial.C a)).derivative.eval q : ℝ) : ℂ) * psi q) ∧
    (∀ gamma gammaPrime : ℝ, 0 < gamma → 0 < gammaPrime →
      ∀ psi : ℝ → ℂ, MemLp psi 2 volume →
      squeezeWave ((gamma / gammaPrime) ^ (-(1 : ℝ) / 3))
        (cubicWave gammaPrime (squeezeWave ((gamma / gammaPrime) ^ ((1 : ℝ) / 3)) psi)) =
          cubicWave gamma psi) ∧
    (∀ gamma a q : ℝ,
      phaseCorrection (Polynomial.C gamma * Polynomial.X ^ 3) a q =
        cisPhase (-gamma * (3 * a * q ^ 2 + 3 * a ^ 2 * q + a ^ 3))) := by
  have hf (a : ℝ) (ψ : ℝ → ℂ) (q : ℝ) :
      injectionPositionFiber (injectionInverseSum (injectionJointWave phi ψ)) a q =
        cisPhase (phi.eval (q+a)) * ψ q := by
    simp [injectionPositionFiber,injectionInverseSum,injectionJointWave,injectionPhaseResource,
      add_comm, mul_comm]
  refine ⟨fun a ψ _ q => hf a ψ q, ?_, FeedForward.deg phi, ?_, ?_,
    fun g h hg hh ψ _ => FeedForward.squeeze g h hg hh ψ, ?_⟩
  · intro a ψ _ q
    rw [hf, ← mul_assoc]
    unfold phaseCorrection cisPhase
    rw [← Complex.exp_add, ← mul_add, Complex.ofReal_sub,sub_add_cancel]
  · intro h a
    let p := (phi - phi.comp (Polynomial.X + Polynomial.C a)).derivative
    have hp : p.natDegree ≤ 1 :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (FeedForward.deg phi h a) 1)
    refine ⟨p.coeff 1, p.coeff 0, fun q => ?_⟩
    change p.eval q = _
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
    simp
  · intro a q ψ _ hd
    have he : phaseCorrection phi a = fun x =>
        cisPhase ((phi - phi.comp (Polynomial.X + Polynomial.C a)).eval x) := by
      funext x
      simp [phaseCorrection,Polynomial.eval_comp]
    rw [he]
    exact FeedForward.momentum _ ψ q hd
  · intro g a q
    simp only [phaseCorrection,Polynomial.eval_mul,Polynomial.eval_C, Polynomial.eval_pow,Polynomial.eval_X]
    congr 1
    ring

end
