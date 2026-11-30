-- Prove2me | Definitions.hex_96.hex_d7.Def_MarkovScatteringCharged_FourPhase
-- name    : MarkovScatteringCharged_FourPhase
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:18.113234+00:00
-- url     : https://prove2.me/theorems/96d7cc29-942f-5d8e-81df-7f514111ecc9
-- title:
--   Shared-site coefficient context · FourPhase
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/FourPhase.lean

import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite complex transfer on supplied states has an ordinary stochastic
realization on those states with a four-valued phase tag. The same readout
composes for any finite word of transfers. -/

namespace MarkovScattering.FourPhase
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def phase (r : Fin 4) : ℂ := ![1, Complex.I, -1, -Complex.I] r

def weight (z : ℂ) (r : Fin 4) : ℝ :=
  ![max z.re 0, max z.im 0, max (-z.re) 0, max (-z.im) 0] r

theorem phase_add (r s : Fin 4) : phase (r+s) = phase r * phase s := by
  fin_cases r <;> fin_cases s <;> norm_num [phase, Fin.reduceFinMk, Complex.I_mul_I] <;> rfl

theorem sum_phase : ∑ r, phase r = 0 := by simp [Fin.sum_univ_four, phase]

theorem weight_nonneg (z : ℂ) (r : Fin 4) : 0 ≤ weight z r := by
  fin_cases r <;> simp [weight]

theorem decompose (z : ℂ) : (∑ r, (weight z r : ℂ) * phase r) = z := by
  have parts (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  apply Complex.ext <;> simp [Fin.sum_univ_four, weight, phase] <;> linarith [parts z.re, parts z.im]

private def shifted {R : Type*} [AddCommMonoid R] (w : Fin 4 → R) (r s : Fin 4) : R :=
  ∑ j, if r+j=s then w j else 0

private theorem apply_shift {R : Type*} [CommSemiring R] (w f : Fin 4 → R) (r : Fin 4) :
    ∑ s, shifted w r s * f s = ∑ j, w j * f (r+j) := by
  simp only [shifted, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem sum_shift (w : Fin 4 → ℝ) (r : Fin 4) : ∑ s, shifted w r s = ∑ j, w j := by
  simpa using apply_shift w (fun _ => 1) r

def rowCost (A : X → X → ℂ) (x : X) : ℝ := ∑ y, ∑ r, weight (A x y) r

def scale (A : X → X → ℂ) : ℝ := 1 + ∑ x, rowCost A x

omit [DecidableEq X] in
theorem rowCost_nonneg (A : X → X → ℂ) (x : X) : 0 ≤ rowCost A x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun r _ => weight_nonneg _ r

omit [DecidableEq X] in
theorem scale_pos (A : X → X → ℂ) : 0 < scale A := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun x _ => rowCost_nonneg A x)
  unfold scale
  linarith

omit [DecidableEq X] in
private theorem padding_nonneg (A : X → X → ℂ) (x : X) : 0 ≤ (scale A - rowCost A x) / 4 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := rowCost A) (fun y _ => rowCost_nonneg A y)
    (Finset.mem_univ x)
  unfold scale
  linarith

/-- Unused row mass randomizes the four phases uniformly at the current site.
Its expected phase is zero. -/
def kernel (A : X → X → ℂ) (s t : X × Fin 4) : ℝ :=
  (shifted (weight (A s.1 t.1)) s.2 t.2 +
    if s.1 = t.1 then (scale A - rowCost A s.1) / 4 else 0) / scale A

theorem kernel_nonneg (A : X → X → ℂ) (s t : X × Fin 4) : 0 ≤ kernel A s t := by
  apply div_nonneg _ (scale_pos A).le
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro j _
    split <;> simp [weight_nonneg]
  · split
    · exact padding_nonneg _ _
    · exact le_rfl

theorem kernel_row (A : X → X → ℂ) (s : X × Fin 4) : ∑ t, kernel A s t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [kernel, ← Finset.sum_div, Finset.sum_add_distrib, sum_shift]
  rw [← rowCost]
  rw [Finset.sum_comm (f := fun (y : X) (_ : Fin 4) =>
    if s.1 = y then (scale A - rowCost A s.1) / 4 else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [(scale_pos A).ne']
  ring

def lift (f : X → ℂ) (s : X × Fin 4) : ℂ := phase s.2 * f s.1

def act (A : X → X → ℂ) (f : X → ℂ) (x : X) : ℂ := ∑ y, A x y * f y

def observe (A : X → X → ℂ) (g : X × Fin 4 → ℂ) (s : X × Fin 4) : ℂ :=
  ∑ t, (kernel A s t : ℂ) * g t

private theorem castShift (w : Fin 4 → ℝ) (r s : Fin 4) :
    (↑(shifted w r s) : ℂ) = shifted (fun j => (w j : ℂ)) r s := by
  simp [shifted, apply_ite Complex.ofReal]

private theorem phase_shift (z : ℂ) (r : Fin 4) :
    (∑ s, (↑(shifted (weight z) r s) : ℂ) * phase s) = phase r * z := by
  simp_rw [castShift]
  rw [apply_shift]
  simp_rw [phase_add, mul_left_comm (↑(weight z _) : ℂ) (phase r)]
  rw [← Finset.mul_sum, decompose]

/-- One ordinary stochastic step gives the supplied complex linear operator
on the phase observable, with its known real normalization. -/
theorem observe_lift (A : X → X → ℂ) (f : X → ℂ) (s : X × Fin 4) :
    observe A (lift f) s = (phase s.2 * act A f s.1) / (scale A : ℂ) := by
  unfold observe
  rw [Fintype.sum_prod_type]
  simp only [kernel, lift, Complex.ofReal_div, Complex.ofReal_add, div_mul_eq_mul_div,
    ← Finset.sum_div, add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, phase_shift]
  simp only [Finset.mul_sum, act]
  congr 1
  have hzero (y : X) :
      (∑ j, (↑(if s.1 = y then (scale A - rowCost A s.1) / 4 else 0) : ℂ) * phase j) = 0 := by
    rw [← Finset.mul_sum, sum_phase, mul_zero]
  simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero, mul_assoc]

/-- The terminal value after a finite word of supplied complex operations. -/
def applyWord (f : X → ℂ) : List (X → X → ℂ) → X → ℂ
  | [] => f
  | A :: tail => act A (applyWord f tail)

def observeWord (g : X × Fin 4 → ℂ) : List (X → X → ℂ) → X × Fin 4 → ℂ
  | [] => g
  | A :: tail => observe A (observeWord g tail)

theorem observe_word (w : List (X → X → ℂ)) (f : X → ℂ) (s : X × Fin 4) :
    observeWord (lift f) w s = (phase s.2 * applyWord f w s.1) / ((w.map (fun A => (scale A : ℂ))).prod) := by
  induction w generalizing s with
  | nil => simp [observeWord, applyWord, lift]
  | cons A t ih =>
    simp only [observeWord, applyWord, List.map_cons, List.prod_cons]
    calc
      _ = observe A (lift (applyWord f t)) s / (t.map (fun B => (scale B : ℂ))).prod := by
        simp only [observe, ih, lift, ← mul_div_assoc, ← Finset.sum_div]
      _ = _ := by rw [observe_lift, div_div]

end
end MarkovScattering.FourPhase


