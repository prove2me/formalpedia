-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.der_pow
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:47.75685+00:00
-- url     : https://prove2.me/submissions/1df15ca3-9dbe-474c-8172-fae32c1fb62f

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility

section
variable {r n : ℕ} (a b : Fin r)

theorem aux_der_X (v : Fin r × Fin n) : der r n a b (X v) = if v.1 = b then X (a, v.2) else 0 := by
  unfold der
  rw [mkDerivation_X]

theorem aux_gen_X (v : Fin r × Fin n) : rowGen ℚ a b (X v : MvPolynomial (Fin r × Fin n) ℚ) =
    Polynomial.C (X v) + (if v.1 = b then Polynomial.X * Polynomial.C (X (a, v.2)) else 0) := by
  unfold rowGen
  rw [aeval_X]

theorem aux_gen_C (c : ℚ) : rowGen ℚ a b (C c : MvPolynomial (Fin r × Fin n) ℚ) = Polynomial.C (C c) := by
  unfold rowGen
  rw [aeval_C]; rfl

theorem aux_ode (f : MvPolynomial (Fin r × Fin n) ℚ) :
    Polynomial.derivative (rowGen ℚ a b f) * (1 + (if a = b then Polynomial.X else 0)) =
      rowGen ℚ a b (der r n a b f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : der r n a b (C c) = 0 := (der r n a b).map_algebraMap c
    rw [h, map_zero, aux_gen_C, Polynomial.derivative_C, zero_mul]
  | add p q hp hq => rw [map_add, map_add, add_mul, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    have hv : Polynomial.derivative (rowGen ℚ a b (X v : MvPolynomial (Fin r × Fin n) ℚ)) * (1 + (if a = b then Polynomial.X else 0))
        = rowGen ℚ a b (der r n a b (X v)) := by
      rw [aux_der_X, aux_gen_X]
      by_cases h : v.1 = b
      · rw [if_pos h, if_pos h, map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, one_mul, aux_gen_X]
        by_cases hab : a = b
        · rw [if_pos hab, if_pos (show (a, v.2).1 = b from hab)]
          ring
        · rw [if_neg hab, if_neg (show ¬ (a, v.2).1 = b from hab), add_zero, add_zero, mul_one]
      · rw [if_neg h, if_neg h, add_zero, Polynomial.derivative_C, zero_mul, map_zero]
    rw [map_mul, Polynomial.derivative_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      ← hp, ← hv]
    ring

theorem aux_zero (f : MvPolynomial (Fin r × Fin n) ℚ) : rowDiv ℚ a b 0 f = f := by
  unfold rowDiv
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have h : (Polynomial.evalRingHom (0 : MvPolynomial (Fin r × Fin n) ℚ)).comp (rowGen ℚ a b).toRingHom
      = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · show Polynomial.eval 0 (rowGen ℚ a b (C c)) = C c
      rw [aux_gen_C, Polynomial.eval_C]
    · show Polynomial.eval 0 (rowGen ℚ a b (X v)) = X v
      rw [aux_gen_X]
      split_ifs <;> simp
  exact RingHom.congr_fun h f

theorem aux_succ (k : ℕ) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    ((k + 1 : ℕ) : ℚ) • rowDiv ℚ a b (k + 1) f =
      rowDiv ℚ a b k (der r n a b f) - (if a = b then (k : ℚ) • rowDiv ℚ a b k f else 0) := by
  have h := congrArg (fun P => P.coeff k) (aux_ode a b f)
  simp only [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
  unfold rowDiv
  rw [← h]
  have e1 : ((k + 1 : ℕ) : ℚ) • (rowGen ℚ a b f).coeff (k+1) = (rowGen ℚ a b f).coeff (k+1) * ((k : MvPolynomial (Fin r × Fin n) ℚ) + 1) := by
    rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have e2 : (Polynomial.derivative (rowGen ℚ a b f) * (if a = b then Polynomial.X else 0)).coeff k
      = (if a = b then (k : ℚ) • (rowGen ℚ a b f).coeff k else 0) := by
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab]
      cases k with
      | zero => rw [Polynomial.coeff_mul_X_zero]; simp
      | succ m =>
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, mul_comm]
        push_cast; ring
    · rw [if_neg hab, if_neg hab, mul_zero, Polynomial.coeff_zero]
  rw [e1, e2]
  ring

theorem aux_one (f : MvPolynomial (Fin r × Fin n) ℚ) : rowDiv ℚ a b 1 f = der r n a b f := by
  have h := aux_succ a b 0 f
  rw [zero_add, Nat.cast_one, one_smul, aux_zero, Nat.cast_zero, zero_smul, ite_self, sub_zero] at h
  exact h
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
theorem _root_.solution {r n : ℕ} (a b : Fin r) (hab : a ≠ b) (k : ℕ) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    rowDiv ℚ a b k f = ((k.factorial : ℚ)⁻¹) • ((der r n a b : Module.End ℚ _) ^ k) f  := by
  induction k generalizing f with
  | zero => rw [aux_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]; rfl
  | succ k ih =>
    have h := aux_succ a b k f
    rw [if_neg hab, sub_zero, ih] at h
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have e : (((der r n a b : Module.End ℚ _) ^ k) (der r n a b f)) = ((der r n a b : Module.End ℚ _) ^ (k+1)) f := by
      rw [pow_succ]; rfl
    rw [e] at h
    have := congrArg (fun z => ((k + 1 : ℕ) : ℚ)⁻¹ • z) h
    simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
    rw [this, Nat.factorial_succ, Nat.cast_mul, mul_inv]

