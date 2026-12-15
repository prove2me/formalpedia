-- Prove2me | solution 1 for EisertEntQIT.QuantumGames.example_6_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:14:29.659837+00:00
-- url     : https://prove2.me/submissions/2e217f25-d2a7-48c6-91fc-be0cb19b825c

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

open scoped Kronecker Matrix

namespace EisertEntQIT.QuantumGames.Ex66

open EisertEntQIT.QuantumGames

lemma trace_proj_mul_proj (v w : TwoQubitVec) :
    Matrix.trace (Matrix.vecMulVec v (star v) * Matrix.vecMulVec w (star w)) =
      (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Finset.sum_mul_sum, star_sum, star_mul', star_star, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma localAction_proj (ψ : TwoQubitVec) (U V : Op) :
    localAction (projector ψ) U V =
      Matrix.vecMulVec ((U ⊗ₖ V) *ᵥ ψ) (star ((U ⊗ₖ V) *ᵥ ψ)) := by
  rw [localAction, projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma outcomeProb_eq (ψ : TwoQubitVec) (U V : Op) (x y : Fin 2) :
    outcomeProb ψ (localAction (projector ψ) U V) x y =
      Complex.normSq (star (outcomeVec ψ x y) ⬝ᵥ ((U ⊗ₖ V) *ᵥ ψ)) := by
  rw [outcomeProb, localAction_proj, projector, trace_proj_mul_proj, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]


lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma amp (a b : ℝ) (x y : Fin 2) :
    star (outcomeVec psiCC x y) ⬝ᵥ ((rot a ⊗ₖ rot b) *ᵥ psiCC) =
      ((![Real.cos (a / 2), Real.sin (a / 2)] x * ![Real.cos (b / 2), Real.sin (b / 2)] y : ℝ) :
        ℂ) := by
  fin_cases x <;> fin_cases y <;>
  simp [outcomeVec, classicalOp, opC, opD, psiCC, rot, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Pi.single_apply] <;>
  ring_nf <;> simp only [sqrt2_inv_sq, Complex.I_sq] <;> ring


lemma payoff_rot (T : Fin 2 → Fin 2 → ℝ) (a b : ℝ) :
    payoff psiCC T (rot a) (rot b) =
      ∑ x : Fin 2, ∑ y : Fin 2, T x y *
        (![Real.cos (a / 2) ^ 2, Real.sin (a / 2) ^ 2] x *
          ![Real.cos (b / 2) ^ 2, Real.sin (b / 2) ^ 2] y) := by
  simp only [payoff, expectedPayoff, outcomeProb_eq, amp, Complex.normSq_ofReal]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  fin_cases x <;> fin_cases y <;> simp <;> ring

lemma opC_eq : opC = rot 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [opC, rot]

lemma opD_eq : opD = rot Real.pi := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [opD, rot]

lemma chA_rot (a b : ℝ) :
    chickenPayoffA (rot a) (rot b) =
      -4 * (Real.cos (a / 2) ^ 2 * Real.cos (b / 2) ^ 2) + 2 * Real.cos (a / 2) ^ 2 +
        8 * Real.cos (b / 2) ^ 2 := by
  rw [chickenPayoffA, payoff_rot]
  simp [Fin.sum_univ_two, chickenTableA, Real.sin_sq]
  ring

lemma chB_rot (a b : ℝ) :
    chickenPayoffB (rot a) (rot b) =
      -4 * (Real.cos (a / 2) ^ 2 * Real.cos (b / 2) ^ 2) + 8 * Real.cos (a / 2) ^ 2 +
        2 * Real.cos (b / 2) ^ 2 := by
  rw [chickenPayoffB, payoff_rot]
  simp [Fin.sum_univ_two, chickenTableB, Real.sin_sq]
  ring

end EisertEntQIT.QuantumGames.Ex66

open EisertEntQIT.QuantumGames EisertEntQIT.QuantumGames.Ex66 in
theorem solution :
    opC = rot 0 ∧ opD = rot Real.pi ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ θB ∈ Set.Icc 0 Real.pi,
      chickenPayoffA (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, chickenTableA x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y) ∧
      chickenPayoffB (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, chickenTableB x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y)) ∧
    (∀ x y : Fin 2,
      IsNashEquilibrium S61 S61 chickenPayoffA chickenPayoffB (classicalOp x) (classicalOp y) ↔
        x ≠ y) := by
  have hD : opD ∈ S61 := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, opD_eq⟩
  have hC : opC ∈ S61 := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, opC_eq⟩
  have hc1 : ∀ θ : ℝ, Real.cos (θ / 2) ^ 2 ≤ 1 := fun θ => by
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2), sq_nonneg (Real.sin (θ / 2))]
  have hc0 : ∀ θ : ℝ, 0 ≤ Real.cos (θ / 2) ^ 2 := fun θ => sq_nonneg _
  refine ⟨opC_eq, opD_eq, fun a _ b _ =>
    ⟨by rw [chickenPayoffA, payoff_rot], by rw [chickenPayoffB, payoff_rot]⟩, ?_⟩
  intro x y
  fin_cases x <;> fin_cases y
  · simp only [ne_eq, not_true_eq_false, iff_false]
    rintro ⟨_, _, hA, _⟩
    have h := hA ⟨opD, hD⟩
    simp only [classicalOp, Fin.zero_eta, Matrix.cons_val_zero] at h
    rw [opC_eq, opD_eq, chA_rot, chA_rot] at h
    norm_num at h
  · simp only [Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, iff_true]
    refine ⟨hC, hD, ?_, ?_⟩
    · rintro ⟨_, θ, -, rfl⟩
      simp only [classicalOp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [opC_eq, opD_eq, chA_rot, chA_rot]
      norm_num
      linarith [hc1 θ, Real.abs_cos_le_one (θ / 2)]
    · rintro ⟨_, θ, -, rfl⟩
      simp only [classicalOp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [opC_eq, opD_eq, chB_rot, chB_rot]
      norm_num
      linarith [hc0 θ]
  · simp only [Fin.zero_eta, Fin.mk_one, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
    refine ⟨hD, hC, ?_, ?_⟩
    · rintro ⟨_, θ, -, rfl⟩
      simp only [classicalOp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [opC_eq, opD_eq, chA_rot, chA_rot]
      norm_num
      linarith [hc0 θ]
    · rintro ⟨_, θ, -, rfl⟩
      simp only [classicalOp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [opC_eq, opD_eq, chB_rot, chB_rot]
      norm_num
      linarith [hc1 θ, Real.abs_cos_le_one (θ / 2)]
  · simp only [ne_eq, not_true_eq_false, iff_false]
    rintro ⟨_, _, hA, _⟩
    have h := hA ⟨opC, hC⟩
    simp only [classicalOp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [opC_eq, opD_eq, chA_rot, chA_rot] at h
    norm_num at h
