-- Prove2me | Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
-- name    : CVQC_QuantumCircuits_d5ded99746
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:25:26.484478+00:00
-- url     : https://prove2.me/theorems/86b32b9b-9f48-51d7-9e4f-997f960ef8db
-- title:
--   Finite transcript expansions, dyadic rounding and stopped defect bounds
-- statement:
--   An interaction is expanded as a finite sum over its measurement paths. For both the prescribed-message and adaptive-message models, a branch carries its accumulated transcript and unnormalized state. Its contribution to an output is the final Born weight if the verifier's decision equals that output. The adaptive expansion allows the computation to be split at an intermediate round, keeping the full prefix transcript and branch state as the input to the remaining interaction.
--
--   For a law on a finite set $A$, the rounding construction allocates integer counts to $m>0$ equally likely tickets and assigns the leftover tickets to a chosen fallback outcome. The rounded law is normalized and has total variation error at most $(|A|-1)/m$. Consecutive ticket intervals realize these counts. For a conditioning event of original mass at least $\gamma>0$ and an approximation at total variation distance at most $\delta<\gamma$, the approximate event has mass at least $\gamma-\delta$, and conditional expectations of effects between zero and one differ by at most $2\delta/\gamma$.
--
--   The security-scale estimates specialize the subexponential QFHE assumption to power-sized parameters and bound polynomial costs on this scale. The stopped-defect expansion separates low-degree terms in a multilinear expression from the remainder obtained when the defect threshold is reached. Bounding each cross term by the geometric mean of its left and right physical branch weights gives exponential suppression of the stopped remainder when those two weighted budgets satisfy the stated bounds.
--
--   LeanCVQC source at the checked commit. [NativeFixedTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFixedTranscript.lean) · [SubexponentialSecurityScale](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SubexponentialSecurityScale.lean) · [FiniteDyadicRounding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteDyadicRounding.lean) · [FiniteTicketIntervals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteTicketIntervals.lean) · [NativeAdaptiveTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveTranscript.lean) · [StoppedDefect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_StoppedDefect.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFixedTranscript.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_2f.hex_e6.Def_QSampVerif_IsSubexpQFHE
import Mathlib


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFixedTranscript


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

abbrev Transcript := List (Str × Str)

/-- Outcome coordinates before a fixed verifier round. A missing prover
step has exactly one empty reply and leaves the state unchanged. -/
def Outcome {n : ℕ} : Option (RoundStep n) → Type
  | none => Unit
  | some s => Qubits s.outW.length

instance {n : ℕ} (s : Option (RoundStep n)) : Fintype (Outcome s) := by
  cases s with
  | none => exact inferInstanceAs (Fintype Unit)
  | some s => exact inferInstanceAs (Fintype (Qubits s.outW.length))

def reply {n : ℕ} : (s : Option (RoundStep n)) → Outcome s → Str
  | none => fun _ => []
  | some _ => List.ofFn

noncomputable def response {n : ℕ} : (s : Option (RoundStep n)) → Str → QState n → Outcome s → QState n
  | none => fun _ ψ _ => ψ
  | some s => fun msg ψ a => project s.outW a (runLayered s.circ (loadX s.inW (padEnc msg) ψ))

def Path (P : Prover) : ℕ → ℕ → Type
  | _, 0 => Unit
  | i, k + 1 => Outcome P.steps[i]? × Path P (i + 1) k

instance (P : Prover) (i k : ℕ) : Fintype (Path P i k) := by
  induction k generalizing i with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih (i + 1)
    exact inferInstanceAs (Fintype (Outcome P.steps[i]? × Path P (i + 1) k))

/-- The exact projected state of an ordered report branch for a fixed sequence
of verifier messages. No outcome probability is normalized along the path. -/
noncomputable def pathState (P : Prover) (message : ℕ → Str) :
    (i k : ℕ) → Path P i k → QState P.n → QState P.n
  | _, 0, _, ψ => ψ
  | i, k + 1, (a, tail), ψ =>
    pathState P message (i + 1) k tail (response P.steps[i]? (message i) ψ a)

/-- The original raw report record, in chronological order. -/
def pathTranscript (P : Prover) (message : ℕ → Str) : (i k : ℕ) → Path P i k → Transcript
  | _, 0, _ => []
  | i, k + 1, (a, tail) => (message i, reply P.steps[i]? a) :: pathTranscript P message (i + 1) k tail

theorem pathTranscript_length (P : Prover) (message : ℕ → Str) (i k : ℕ) (path : Path P i k) :
    (pathTranscript P message i k path).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rcases path with ⟨a, tail⟩; simp [pathTranscript, ih]

/-- Fixed private verifier randomness is part of the message and decision
functions. No additional coins are drawn by this conditional transcript law. -/
def party (next : Transcript → Str) (accept : Transcript → Bool) : ClassicalParty where
  coins := fun _ => 0
  msg := fun tr _ => next tr
  out := fun tr => some [accept tr]

private theorem cvqcPrivate1_zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- Up to a round cutoff where the private tape determines the outgoing
messages, the actual quantum interaction is exactly the sum over its
projected raw-report paths, with the original terminal decision on each. -/
theorem runFrom_eq_paths (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ =
      ∑ a : Path P i k, if accept (tr ++ pathTranscript P message i k a) then
        bornWeight (pathState P message i k a ψ) else 0 := by
  induction k generalizing i tr ψ with
  | zero =>
    change (bornWeight ψ * (if (some [accept tr] : Option Str) = some [true] then 1 else 0)) =
      ∑ _ : Unit, if accept (tr ++ []) then bornWeight ψ else 0
    by_cases h : accept tr <;> simp [h]
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    let f (msg raw : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(msg, raw)]) φ
    change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
      | none => f (next tr) [] ψ
      | some s => ∑ a : Qubits s.outW.length, f (next tr) (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, cvqcPrivate1_zero_coin_sum, hNext]
    trans (∑ a : Outcome P.steps[i]?, f (message i) (reply P.steps[i]? a) (response P.steps[i]? (message i) ψ a))
    · generalize h : P.steps[i]? = s
      cases s with
      | none => change f (message i) [] ψ = ∑ _ : Unit, f (message i) [] ψ; simp
      | some s => rfl
    change _ = ∑ a : Outcome P.steps[i]? × Path P (i + 1) k,
      (if accept (tr ++ ((message i, reply P.steps[i]? a.1) :: pathTranscript P message (i + 1) k a.2)) then
        bornWeight (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1)) else 0)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hLen' : (tr ++ [(message i, reply P.steps[i]? a)]).length = i + 1 := by
      simp [hLen]
    have hs := ih (i + 1) (tr ++ [(message i, reply P.steps[i]? a)]) hLen'
      (by omega) (response P.steps[i]? (message i) ψ a)
    simpa only [List.append_assoc, List.singleton_append] using hs

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SubexponentialSecurityScale


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- One fixed power and error function provide every eventual simulation
budget, with room for an exponential quadratic loss. -/
def QFHEPowerSecurity (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
    let κ := μ ^ b
    let σ := Real.exp (budget * (μ : ℝ)^2)
    (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ σ →
      indcpaAdvantage S κ L A ≤ η μ) ∧
    (∀ L, S.CorrectWithin κ L σ (η μ)) ∧
    Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ))

/-- The polynomial security parameter from the paper absorbs an exponential quadratic
simulation budget and loss factor, eventually uniformly in the public depth bound. -/
theorem IsSubexpQFHE.powerSecurityWithLoss {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ QFHEPowerSecurity S b η := by
  obtain ⟨_, a, c₁, c₂, κ₀, ha, _, hc₁, hc₂, hCrypto⟩ := hS
  obtain ⟨b, hb⟩ := exists_nat_gt (3 / a)
  have hbPower : (3 : ℝ) < (b : ℝ) * a := (div_lt_iff₀ ha).mp hb
  have hbpos : 0 < b := by
    by_contra h
    have hz : b = 0 := by omega
    simp [hz] at hbPower
    linarith
  let η (μ : ℕ) := Real.exp (-(c₂ * ((μ ^ b : ℕ) : ℝ) ^ a))
  refine ⟨b, η, hbpos, fun _ => Real.exp_pos _, ?_⟩
  intro budget loss
  let M := 1 + κ₀ + ⌈budget / c₁⌉₊ + ⌈(loss + 1) / c₂⌉₊
  refine ⟨M, fun μ hμ => ?_⟩
  have hμκ : κ₀ ≤ μ := by unfold M at hμ; omega
  have hμone : 1 ≤ μ := by unfold M at hμ; omega
  have hμoneR : (1 : ℝ) ≤ μ := by exact_mod_cast hμone
  have hμnonneg : 0 ≤ (μ : ℝ) := Nat.cast_nonneg _
  have hκ : κ₀ ≤ μ ^ b := hμκ.trans (by
    calc
      μ = μ ^ 1 := (pow_one _).symm
      _ ≤ μ ^ b := Nat.pow_le_pow_right (by omega) (by omega))
  have hPower : (μ : ℝ)^3 ≤ ((μ ^ b : ℕ) : ℝ)^a := calc
    (μ : ℝ)^3 = (μ : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    _ ≤ (μ : ℝ)^((b : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hμoneR hbPower.le
    _ = _ := by rw [Real.rpow_mul hμnonneg, Real.rpow_natCast, Nat.cast_pow]
  have hBudget : budget ≤ c₁ * (μ : ℝ) := by
    have hceil : ⌈budget / c₁⌉₊ ≤ μ := by unfold M at hμ; omega
    have hdiv : budget / c₁ ≤ (μ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    simpa only [mul_comm] using (div_le_iff₀ hc₁).mp hdiv
  have hLoss : loss + 1 ≤ c₂ * (μ : ℝ) := by
    have hceil : ⌈(loss + 1) / c₂⌉₊ ≤ μ := by unfold M at hμ; omega
    have hdiv : (loss + 1) / c₂ ≤ (μ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    simpa only [mul_comm] using (div_le_iff₀ hc₂).mp hdiv
  have hBudget' : budget * (μ : ℝ)^2 ≤ c₁ * ((μ ^ b : ℕ) : ℝ)^a := calc
    _ ≤ (c₁ * (μ : ℝ)) * (μ : ℝ)^2 := mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)
    _ = c₁ * (μ : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hc₁.le
  have hLoss' : (loss + 1) * (μ : ℝ)^2 ≤ c₂ * ((μ ^ b : ℕ) : ℝ)^a := calc
    _ ≤ (c₂ * (μ : ℝ)) * (μ : ℝ)^2 := mul_le_mul_of_nonneg_right hLoss (sq_nonneg _)
    _ = c₂ * (μ : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hc₂.le
  have hBound := Real.exp_le_exp.mpr hBudget'
  refine ⟨fun L A hValid hSize => (hCrypto (μ ^ b) hκ L).1 A hValid (hSize.trans hBound), ?_, ?_⟩
  · intro L C hValid hDepth hSize
    exact (hCrypto (μ ^ b) hκ L).2 C hValid hDepth (hSize.trans hBound)
  · dsimp only [η]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hSquare : (μ : ℝ) ≤ (μ : ℝ)^2 := by
      rw [pow_two]
      nlinarith [mul_nonneg (sub_nonneg.mpr hμoneR) hμnonneg]
    linarith


private theorem cvqcPrivate2_natPolynomial_eval_le_monomial (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ p.eval 1 * (m + 1) ^ p.natDegree := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hDegree))

/-- A fixed natural-coefficient polynomial preserves an exponential
resource bound at any scale bounded below by one. -/
theorem natPolynomial_eval_le_exp_of_one_le (p : Polynomial ℕ) {m : ℕ} {a scale : ℝ}
    (ha : 1 ≤ a) (hScale : 0 ≤ scale) (hm : (m : ℝ) ≤ Real.exp (scale * a)) :
    ((p.eval m : ℕ) : ℝ) ≤ Real.exp ((((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (scale + 1)) * a) := by
  have hExpOne : (1 : ℝ) ≤ Real.exp (scale * a) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hScale (zero_le_one.trans ha))
  have hExpTwo : (2 : ℝ) ≤ Real.exp a :=
    (show (2 : ℝ) ≤ a + 1 by linarith).trans (Real.add_one_le_exp _)
  have hmOne : (m : ℝ) + 1 ≤ Real.exp ((scale + 1) * a) := calc
    _ ≤ Real.exp (scale * a) + Real.exp (scale * a) := add_le_add hm hExpOne
    _ = 2 * Real.exp (scale * a) := by ring
    _ ≤ Real.exp a * Real.exp (scale * a) :=
      mul_le_mul_of_nonneg_right hExpTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hCoeff : ((p.eval 1 : ℕ) : ℝ) ≤ Real.exp (((p.eval 1 : ℕ) : ℝ) * a) := by
    have hc : 0 ≤ ((p.eval 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right hc ha).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hPoly : ((p.eval m : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ p.natDegree := by
    exact_mod_cast cvqcPrivate2_natPolynomial_eval_le_monomial p m
  calc
    _ ≤ ((p.eval 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ p.natDegree := hPoly
    _ ≤ Real.exp (((p.eval 1 : ℕ) : ℝ) * a) *
        (Real.exp ((scale + 1) * a)) ^ p.natDegree := by
      exact mul_le_mul hCoeff (pow_le_pow_left₀ (by positivity) hmOne _) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- In particular, the quadratic security scale is preserved by a
fixed polynomial bound. -/
theorem natPolynomial_eval_le_exp (p : Polynomial ℕ) {m μ : ℕ} {scale : ℝ}
    (hμ : 1 ≤ μ) (hScale : 0 ≤ scale) (hm : (m : ℝ) ≤ Real.exp (scale * (μ : ℝ)^2)) :
    ((p.eval m : ℕ) : ℝ) ≤
      Real.exp ((((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (scale + 1)) * (μ : ℝ)^2) := by
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  exact natPolynomial_eval_le_exp_of_one_le p (by nlinarith : (1 : ℝ) ≤ (μ : ℝ)^2) hScale hm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteDyadicRounding


set_option autoImplicit false

namespace QSampVerif.FiniteDyadicRounding

open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Round all nonfallback categories down, placing the remaining tickets
in a distinguished fallback category. -/
noncomputable def tickets (m : ℕ) (μ : A → ℝ) (fallback : A) (a : A) : ℕ :=
  if a = fallback then m - ∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊
  else ⌊(m : ℝ) * μ a⌋₊

noncomputable def law (m : ℕ) (μ : A → ℝ) (fallback : A) (a : A) : ℝ :=
  (tickets m μ fallback a : ℝ) / m

private theorem cvqcPrivate3_spent_le (m : ℕ) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) :
    (∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊) ≤ m := by
  have hCast (a : A) : (⌊(m : ℝ) * μ a⌋₊ : ℝ) ≤ (m : ℝ) * μ a :=
    Nat.floor_le (mul_nonneg (by positivity) (hμ a))
  have hSum : (∑ a ∈ Finset.univ.erase fallback, μ a) ≤ 1 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset A) μ (Finset.mem_univ fallback)
    linarith [hμ fallback]
  exact_mod_cast (calc
    ((∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊ : ℕ) : ℝ) =
        ∑ b ∈ Finset.univ.erase fallback, (⌊(m : ℝ) * μ b⌋₊ : ℝ) := by push_cast; rfl
    _ ≤ ∑ b ∈ Finset.univ.erase fallback, (m : ℝ) * μ b := Finset.sum_le_sum fun a _ => hCast a
    _ = (m : ℝ) * (∑ b ∈ Finset.univ.erase fallback, μ b) := (Finset.mul_sum ..).symm
    _ ≤ (m : ℝ) := by exact mul_le_of_le_one_right (by positivity) hSum)

theorem tickets_sum (m : ℕ) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) : ∑ a, tickets m μ fallback a = m := by
  have hSpent := cvqcPrivate3_spent_le m μ fallback hμ hNorm
  rw [← Finset.sum_erase_add (Finset.univ : Finset A) (tickets m μ fallback) (Finset.mem_univ fallback)]
  have hOthers : (∑ a ∈ Finset.univ.erase fallback, tickets m μ fallback a) =
      ∑ a ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ a⌋₊ := by
    exact Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha)
  rw [hOthers, tickets, if_pos rfl]
  omega

theorem law_nonneg (m : ℕ) (μ : A → ℝ) (fallback a : A) : 0 ≤ law m μ fallback a := by
  unfold law
  positivity

theorem law_sum (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) : ∑ a, law m μ fallback a = 1 := by
  have h := tickets_sum m μ fallback hμ hNorm
  unfold law
  rw [← Finset.sum_div, ← Nat.cast_sum, h, div_self (by exact_mod_cast hm.ne')]

private theorem cvqcPrivate3_nonfallback_deficit (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback a : A)
    (hμ : 0 ≤ μ a) (ha : a ≠ fallback) :
    0 ≤ μ a - law m μ fallback a ∧ μ a - law m μ fallback a ≤ (1 : ℝ) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPos : 0 ≤ (m : ℝ) * μ a := mul_nonneg hmR.le hμ
  have hLo := Nat.floor_le hPos
  have hHi := Nat.lt_floor_add_one ((m : ℝ) * μ a)
  rw [law, tickets, if_neg ha]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hmR).mpr (by simpa only [mul_comm] using hLo))
  · apply (le_div_iff₀ hmR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hmR.ne']
    linarith

/-- The exact statistical error is the sum of the losses incurred by
rounding the nonfallback categories, at most one ticket per category. -/
theorem finiteTvDist_law_le (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    finiteTvDist μ (law m μ fallback) ≤ ((Finset.univ.erase fallback).card : ℝ) / m := by
  let R := law m μ fallback
  let E := Finset.univ.erase fallback
  let δ := ∑ a ∈ E, (μ a - R a)
  have hDeficit (a : A) (ha : a ∈ E) : 0 ≤ μ a - R a ∧ μ a - R a ≤ (1 : ℝ) / m :=
    cvqcPrivate3_nonfallback_deficit m hm μ fallback a (hμ a) (Finset.ne_of_mem_erase ha)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun a ha => (hDeficit a ha).1
  have hBalance : R fallback - μ fallback = δ := by
    have ha := Finset.sum_erase_add (Finset.univ : Finset A) μ (Finset.mem_univ fallback)
    have hb := Finset.sum_erase_add (Finset.univ : Finset A) R (Finset.mem_univ fallback)
    have hb' : ∑ a, R a = 1 := law_sum m hm μ fallback hμ hNorm
    change R fallback - μ fallback = ∑ a ∈ E, (μ a - R a)
    rw [Finset.sum_sub_distrib]
    linarith
  have hFallback : |μ fallback - R fallback| = δ := by
    rw [abs_sub_comm, hBalance, abs_of_nonneg hδ]
  have hExact : finiteTvDist μ R = δ := by
    unfold finiteTvDist
    rw [← Finset.sum_erase_add (Finset.univ : Finset A) (fun a => |μ a - R a|) (Finset.mem_univ fallback),
      hFallback]
    have hS : (∑ a ∈ E, |μ a - R a|) = δ := by
      exact Finset.sum_congr rfl fun a ha => abs_of_nonneg (hDeficit a ha).1
    rw [hS]
    ring
  rw [hExact]
  calc
    δ ≤ ∑ a ∈ E, (1 : ℝ) / m := Finset.sum_le_sum fun a ha => (hDeficit a ha).2
    _ = (E.card : ℝ) / m := by simp [div_eq_mul_inv]

/-- An exact integer ticket allocation can be implemented by a uniform
binary draw. Each ticket belongs to one outcome, with the declared law. -/
theorem exists_uniform_ticket_rule (bits : ℕ) (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    ∃ choose : Fin (2 ^ bits) → A, ∀ a : A,
      ((Finset.univ.filter fun j => choose j = a).card : ℝ) / (2 ^ bits : ℕ) =
        law (2 ^ bits) μ fallback a := by
  classical
  let m := 2 ^ bits
  let C := tickets m μ fallback
  have h := tickets_sum m μ fallback hμ hNorm
  have hCard : Fintype.card (Σ a : A, Fin (C a)) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_fin] using h
  let e : Fin m ≃ Σ a : A, Fin (C a) := (Fintype.equivOfCardEq hCard).symm
  refine ⟨fun j => (e j).1, fun a => ?_⟩
  have hCount : (Finset.univ.filter fun j : Fin m => (e j).1 = a).card = C a := by
    let fiber : {p : (Σ b : A, Fin (C b)) // p.1 = a} ≃ Fin (C a) :=
      { toFun := fun p => p.property ▸ p.val.2
        invFun := fun k => ⟨⟨a, k⟩, rfl⟩
        left_inv := by rintro ⟨⟨b, k⟩, hBa⟩; cases hBa; rfl
        right_inv := fun _ => rfl }
    let equivalence : {j : Fin m // (e j).1 = a} ≃ Fin (C a) :=
      (e.subtypeEquivOfSubtype (p := fun p => p.1 = a)).trans fiber
    rw [← Fintype.card_subtype, Fintype.card_congr equivalence, Fintype.card_fin]
  change ((Finset.univ.filter fun j : Fin m => (e j).1 = a).card : ℝ) / m = law m μ fallback a
  rw [hCount]
  rfl

omit [DecidableEq A] in
theorem finiteTvDist_product_le {B : Type*} [Fintype B]
    (μ ν : A → ℝ) (p q : B → ℝ) (hν : ∀ a, 0 ≤ ν a) (hp : ∀ b, 0 ≤ p b)
    (hνNorm : ∑ a, ν a = 1) (hpNorm : ∑ b, p b = 1) :
    finiteTvDist (fun z : A × B => μ z.1 * p z.2) (fun z : A × B => ν z.1 * q z.2) ≤
      finiteTvDist μ ν + finiteTvDist p q := by
  unfold finiteTvDist
  rw [Fintype.sum_prod_type]
  have hPoint (a : A) (b : B) : |μ a * p b - ν a * q b| ≤
      |μ a - ν a| * p b + ν a * |p b - q b| := by
    rw [show μ a * p b - ν a * q b = (μ a - ν a) * p b + ν a * (p b - q b) by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hν a), abs_of_nonneg (hp b)])
  have hSum (a : A) :
      (∑ b, (|μ a - ν a| * p b + ν a * |p b - q b|)) =
        |μ a - ν a| + ν a * (∑ b, |p b - q b|) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpNorm, mul_one]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ a, ∑ b, (|μ a - ν a| * p b + ν a * |p b - q b|) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hPoint a b) (by norm_num)
    _ = _ := by simp only [hSum, Finset.sum_add_distrib, ← Finset.sum_mul, hνNorm, one_mul]; ring

omit [DecidableEq A] in
private theorem cvqcPrivate3_product_sum (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (k : ℕ) :
    (∑ word : Fin k → A, ∏ i, μ (word i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hμ]

omit [DecidableEq A] in
/-- Independent mark/family draws amplify a one-draw TV error only linearly,
even when their later use is adaptive in the prover's quantum transcript. -/
theorem finiteTvDist_iid_le (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμNorm : ∑ a, μ a = 1) (hνNorm : ∑ a, ν a = 1) (k : ℕ) :
    finiteTvDist (fun word : Fin k → A => ∏ i, μ (word i)) (fun word : Fin k → A => ∏ i, ν (word i)) ≤
      (k : ℝ) * finiteTvDist μ ν := by
  classical
  induction k with
  | zero => simp [finiteTvDist]
  | succ k ih =>
    let p : (Fin k → A) → ℝ := fun w => ∏ i, μ (w i)
    let q : (Fin k → A) → ℝ := fun w => ∏ i, ν (w i)
    let e : (Fin (k + 1) → A) ≃ A × (Fin k → A) :=
      ⟨fun w => (w 0, Fin.tail w), fun z => Fin.cons z.1 z.2,
        Fin.cons_self_tail, fun z => by simp⟩
    have hReindex :
        finiteTvDist (fun word : Fin (k + 1) → A => ∏ i, μ (word i))
          (fun word : Fin (k + 1) → A => ∏ i, ν (word i)) =
        finiteTvDist (fun z : A × (Fin k → A) => μ z.1 * p z.2)
          (fun z : A × (Fin k → A) => ν z.1 * q z.2) := by
      unfold finiteTvDist
      congr 1
      refine Fintype.sum_equiv e _ _ (fun word => ?_)
      dsimp only
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    rw [hReindex]
    have hp (w : Fin k → A) : 0 ≤ p w := Finset.prod_nonneg fun _ _ => hμ _
    have hh := finiteTvDist_product_le μ ν p q hν hp hνNorm (cvqcPrivate3_product_sum μ hμNorm k)
    change finiteTvDist p q ≤ (k : ℝ) * finiteTvDist μ ν at ih
    apply hh.trans
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- Independent coordinates can have different state spaces and different
rounding errors. Their joint error is bounded by the sum of the individual
errors, before any adaptive continuation uses the sampled coordinates. -/
theorem finiteTvDist_dependentProduct_le (n : ℕ) (B : Fin n → Type*) [∀ i, Fintype (B i)]
    (μ ν : ∀ i, B i → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμNorm : ∀ i, ∑ a, μ i a = 1) (hνNorm : ∀ i, ∑ a, ν i a = 1) :
    finiteTvDist (fun w : ∀ i, B i => ∏ i, μ i (w i)) (fun w : ∀ i, B i => ∏ i, ν i (w i)) ≤
      ∑ i, finiteTvDist (μ i) (ν i) := by
  classical
  induction n with
  | zero => simp [finiteTvDist]
  | succ n ih =>
    let tail (i : Fin n) := B i.succ
    let p (w : ∀ i, tail i) := ∏ i, μ i.succ (w i)
    let q (w : ∀ i, tail i) := ∏ i, ν i.succ (w i)
    let e := (Fin.consEquiv B).symm
    have hReindex :
        finiteTvDist (fun w : ∀ i, B i => ∏ i, μ i (w i)) (fun w : ∀ i, B i => ∏ i, ν i (w i)) =
        finiteTvDist (fun z : B 0 × (∀ i, tail i) => μ 0 z.1*p z.2)
          (fun z : B 0 × (∀ i, tail i) => ν 0 z.1*q z.2) := by
      unfold finiteTvDist
      congr 1
      refine Fintype.sum_equiv e _ _ (fun w => ?_)
      dsimp only
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
      rfl
    have hp (w : ∀ i, tail i) : 0 ≤ p w := Finset.prod_nonneg fun i _ => hμ i.succ (w i)
    have hpNorm : ∑ w, p w = 1 := by
      unfold p
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hμNorm i.succ
    rw [hReindex,Fin.sum_univ_succ]
    refine (finiteTvDist_product_le (μ 0) (ν 0) p q (hν 0) hp (hνNorm 0) hpNorm).trans ?_
    exact add_le_add_right (ih tail (fun i => μ i.succ) (fun i => ν i.succ) (fun i => hμ i.succ) (fun i => hν i.succ)
      (fun i => hμNorm i.succ) (fun i => hνNorm i.succ)) _

/-- Every normalized stochastic experiment using the rounded mark tape differs
by at most the number of draws times the category rounding error. -/
theorem finiteTvDist_after_dyadic_tape_le {B : Type*} [Fintype B] (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) (bits rounds : ℕ)
    (K : (Fin rounds → A) → B → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1) :
    let ν := law (2 ^ bits) μ fallback
    finiteTvDist (applyFiniteKernel (fun w : Fin rounds → A => ∏ r, μ (w r)) K)
      (applyFiniteKernel (fun w : Fin rounds → A => ∏ r, ν (w r)) K) ≤
        (rounds : ℝ) * (((Finset.univ.erase fallback).card : ℝ) / (2 ^ bits : ℕ)) := by
  let ν := law (2 ^ bits) μ fallback
  have hm : 0 < 2 ^ bits := by positivity
  have hν : ∀ a, 0 ≤ ν a := law_nonneg _ μ fallback
  have hνNorm : ∑ a, ν a = 1 := law_sum _ hm μ fallback hμ hNorm
  dsimp only
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ hK hKNorm).trans
  apply (finiteTvDist_iid_le μ ν hμ hν hNorm hνNorm rounds).trans
  exact mul_le_mul_of_nonneg_left (finiteTvDist_law_le _ hm μ fallback hμ hNorm) (by positivity)

omit [DecidableEq A] in
/-- One bounded effect on a normalized finite law changes by at most
total variation. -/
theorem expectation_error_le (μ ν f : A → ℝ) (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1)
    (hZero : ∀ a, 0 ≤ f a) (hOne : ∀ a, f a ≤ 1) :
    |(∑ a, μ a * f a) - (∑ a, ν a * f a)| ≤ finiteTvDist μ ν := by
  have hCenter :
      (∑ a, (μ a - ν a) * (f a - 1 / 2)) = (∑ a, μ a * f a) - ∑ a, ν a * f a := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, hν, sub_self, sub_zero]
  rw [← hCenter]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold finiteTvDist
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hZero a], by linarith [hOne a]⟩

omit [DecidableEq A] in
noncomputable def eventMass (μ : A → ℝ) (event : A → Bool) : ℝ :=
  ∑ a, μ a * (if event a then 1 else 0)

omit [DecidableEq A] in
noncomputable def eventEffect (μ : A → ℝ) (event : A → Bool) (f : A → ℝ) : ℝ :=
  ∑ a, μ a * (if event a then f a else 0)

omit [DecidableEq A] in
/-- A common event stays common up to the unconditional TV error, and the
normalized conditional effect loses at most (2delta/gamma). This applies
after every randomized adaptive history has been included in the state. -/
theorem conditionalEffect_error_le (μ ν f : A → ℝ) (event : A → Bool) (γ δ : ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) (hνZero : ∀ a, 0 ≤ ν a)
    (hfZero : ∀ a, 0 ≤ f a) (hfOne : ∀ a, f a ≤ 1)
    (hγ : 0 < γ) (hCommon : γ ≤ eventMass μ event) (hδ : finiteTvDist μ ν ≤ δ) (hSmall : δ < γ) :
    γ - δ ≤ eventMass ν event ∧
      |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ 2 * δ / γ := by
  let p := eventMass μ event
  let q := eventMass ν event
  let u := eventEffect μ event f
  let v := eventEffect ν event f
  have hpq : |p - q| ≤ δ :=
    (expectation_error_le μ ν (fun a => if event a then 1 else 0) hμ hν
      (fun a => by split <;> norm_num) (fun a => by split <;> norm_num)).trans hδ
  have huv : |u - v| ≤ δ :=
    (expectation_error_le μ ν (fun a => if event a then f a else 0) hμ hν
      (fun a => by split <;> simp_all) (fun a => by split <;> simp_all)).trans hδ
  have hQ : γ - δ ≤ q := by linarith [(abs_le.mp hpq).2]
  have hp : 0 < p := hγ.trans_le hCommon
  have hq : 0 < q := by linarith
  have hv : 0 ≤ v ∧ v ≤ q := by
    constructor
    · exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (hνZero a) (by split <;> simp_all)
    · apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (by split <;> simp_all) (hνZero a)
  have hvRatio : 0 ≤ v / q ∧ v / q ≤ 1 :=
    ⟨div_nonneg hv.1 hq.le, (div_le_iff₀ hq).mpr (by simpa using hv.2)⟩
  have hRearrange : u / p - v / q = ((u - v) + (v / q) * (q - p)) / p := by
    field_simp [hp.ne', hq.ne']
    ring
  refine ⟨hQ, ?_⟩
  change |u / p - v / q| ≤ _
  rw [hRearrange, abs_div, abs_of_pos hp]
  calc
    _ ≤ (|u - v| + |v / q * (q - p)|) / p := div_le_div_of_nonneg_right (abs_add_le ..) hp.le
    _ ≤ (δ + δ) / p := by
      apply div_le_div_of_nonneg_right _ hp.le
      rw [abs_mul, abs_of_nonneg hvRatio.1, abs_sub_comm q p]
      exact add_le_add huv ((mul_le_of_le_one_left (abs_nonneg _) hvRatio.2).trans hpq)
    _ ≤ _ := by
      rw [← two_mul δ]
      exact div_le_div_of_nonneg_left (by linarith [abs_nonneg (p - q)]) hγ hCommon

end QSampVerif.FiniteDyadicRounding

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteTicketIntervals


set_option autoImplicit false

namespace QSampVerif.FiniteDyadicRounding

private def cvqcPrivate4_sigmaSuccEquiv {n : ℕ} (weight : Fin (n + 1) → ℕ) :
    Fin (weight 0) ⊕ (Σ i : Fin n, Fin (weight i.succ)) ≃ (Σ i : Fin (n + 1), Fin (weight i)) where
  toFun := Sum.elim (fun j => ⟨0, j⟩) (fun p => ⟨p.1.succ, p.2⟩)
  invFun := fun p => Fin.cases (motive := fun i => Fin (weight i) →
    Fin (weight 0) ⊕ (Σ i : Fin n, Fin (weight i.succ)))
      Sum.inl (fun i j => Sum.inr ⟨i, j⟩) p.1 p.2
  left_inv := by
    intro p
    cases p <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases i using Fin.cases <;> rfl

/-- The dyadic bins can be assigned consecutive integer intervals. No
table indexed by the whole exponentially sized ticket space is needed. -/
def intervalTicket : (n : ℕ) → (weight : Fin n → ℕ) → Fin (∑ i, weight i) ≃ Σ i : Fin n, Fin (weight i)
  | 0, weight =>
    let E : IsEmpty (Fin (∑ i : Fin 0, weight i)) := by
      rw [Finset.sum_eq_zero (fun i _ => i.elim0)]
      infer_instance
    @Equiv.equivOfIsEmpty _ _ E ⟨fun p => p.1.elim0⟩
  | n + 1, weight =>
    (finCongr (Fin.sum_univ_succ weight)).trans
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (Equiv.refl _) (intervalTicket n (fun i => weight i.succ))).trans (cvqcPrivate4_sigmaSuccEquiv weight)))

/-- Cumulative lower endpoint of one category interval. -/
def intervalStart : (n : ℕ) → (Fin n → ℕ) → Fin n → ℕ
  | 0, _, i => i.elim0
  | n + 1, weight, i =>
    Fin.cases 0 (fun j => weight 0 + intervalStart n (fun k => weight k.succ) j) i

theorem intervalTicket_symm_value (n : ℕ) (weight : Fin n → ℕ) (i : Fin n) (j : Fin (weight i)) :
    ((intervalTicket n weight).symm ⟨i, j⟩).val = intervalStart n weight i + j.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun i => ∀ j : Fin (weight i),
      ((intervalTicket (n + 1) weight).symm ⟨i, j⟩).val = intervalStart (n + 1) weight i + j.val) ?_ ?_ i j
    · intro j
      change j.val = 0 + j.val
      omega
    · intro i j
      change weight 0 + ((intervalTicket n (fun k => weight k.succ)).symm ⟨i, j⟩).val =
        (weight 0 + intervalStart n (fun k => weight k.succ) i) + j.val
      rw [ih]
      omega

theorem intervalTicket_select_iff (n : ℕ) (weight : Fin n → ℕ) (x : Fin (∑ i, weight i)) (i : Fin n) :
    (intervalTicket n weight x).1 = i ↔
      intervalStart n weight i ≤ x.val ∧ x.val < intervalStart n weight i + weight i := by
  let e := intervalTicket n weight
  constructor
  · intro hi
    change (e x).1 = i at hi
    have he := congrArg Fin.val (e.symm_apply_apply x)
    generalize h : e x = q at hi he
    rcases q with ⟨a, b⟩
    change a = i at hi
    subst a
    have ho := intervalTicket_symm_value n weight i b
    change (e.symm ⟨i, b⟩).val = _ at ho
    have hb := b.isLt
    omega
  · rintro ⟨hl, hr⟩
    let j : Fin (weight i) := ⟨x.val - intervalStart n weight i, by omega⟩
    have h : e.symm ⟨i, j⟩ = x := by
      apply Fin.ext
      rw [intervalTicket_symm_value n weight i j]
      change intervalStart n weight i + (x.val - intervalStart n weight i) = x.val
      omega
    rw [← h, Equiv.apply_symm_apply]

end QSampVerif.FiniteDyadicRounding

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveTranscript


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- On a fixed private tape, the report path determines both the sent
messages and the unnormalized state. Later messages may depend on every
earlier report. -/
def adaptivePath (P : Prover) (next : Transcript → Str) :
    (i k : ℕ) → Path P i k → Transcript → QState P.n → Transcript × QState P.n
  | _, 0, _, tr, ψ => (tr, ψ)
  | i, k + 1, (a, rest), tr, ψ =>
    let message := next tr
    let s := P.steps[i]?
    adaptivePath P next (i + 1) k rest (tr ++ [(message, reply s a)]) (response s message ψ a)

def adaptiveParty (next : Transcript → Str) (decision : Transcript → Option Str) : ClassicalParty where
  coins := fun _ => 0
  msg := fun tr _ => next tr
  out := decision

/-- Finite path expansion for a deterministic verifier on a fixed tape.
The report-dependent MBQC key and command updates use the original
transcript at every branch. -/
theorem runFrom_eq_adaptivePaths (P : Prover) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (adaptiveParty next decision) P z i k tr ψ =
      ∑ a : Path P i k, let leaf := adaptivePath P next i k a tr ψ
        if decision leaf.1 = z then bornWeight leaf.2 else 0 := by
  induction k generalizing i tr ψ with
  | zero =>
    change bornWeight ψ * (if decision tr = z then 1 else 0) =
      ∑ _ : Unit, if decision tr = z then bornWeight ψ else 0
    by_cases h : decision tr = z <;> simp [h]
  | succ k ih =>
    let f (s : Option (RoundStep P.n)) (a : Outcome s) :=
      runFrom (adaptiveParty next decision) P z (i + 1) k
        (tr ++ [(next tr, reply s a)]) (response s (next tr) ψ a)
    have hFirst : runFrom (adaptiveParty next decision) P z i (k + 1) tr ψ =
        ∑ a : Outcome P.steps[i]?, f P.steps[i]? a := by
      simp only [runFrom, adaptiveParty, pow_zero, inv_one, one_mul]
      generalize h : P.steps[i]? = s
      cases s with
      | none =>
        let u : Outcome (none : Option (RoundStep P.n)) := ()
        change (∑ _ : Qubits 0, f none u) = ∑ a : Outcome (none : Option (RoundStep P.n)), f none a
        have hCoin : (∑ _ : Qubits 0, f none u) = f none u := by simp
        rw [hCoin, Finset.sum_eq_single u]
        · intro a _ ha
          exact False.elim (ha (Subsingleton.elim (α := Unit) a u))
        · simp
      | some step =>
        change (∑ _ : Qubits 0, ∑ a : Outcome (some step), f (some step) a) =
          ∑ a : Outcome (some step), f (some step) a
        simp
    rw [hFirst]
    change _ = ∑ a : Outcome P.steps[i]? × Path P (i + 1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    exact ih (i + 1) _ _

/-- A contingent rejection can be omitted from the overall probability
as soon as each corresponding physical report path has zero branch mass. -/
theorem runFrom_ignore_zeroPaths (P : Prover) (next : Transcript → Str)
    (decision baseline : Transcript → Option Str) (z : Option Str)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n)
    (hZero : ∀ a : Path P i k, let leaf := adaptivePath P next i k a tr ψ
      decision leaf.1 ≠ baseline leaf.1 → leaf.2 = 0) :
    runFrom (adaptiveParty next decision) P z i k tr ψ =
      runFrom (adaptiveParty next baseline) P z i k tr ψ := by
  rw [runFrom_eq_adaptivePaths, runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next i k a tr ψ
  by_cases heq : decision leaf.1 = baseline leaf.1
  · change (if decision leaf.1 = z then _ else _) = (if baseline leaf.1 = z then _ else _)
    rw [heq]
  · change (if decision leaf.1 = z then bornWeight leaf.2 else _) =
      (if baseline leaf.1 = z then bornWeight leaf.2 else _)
    rw [hZero a heq]
    simp [bornWeight]

/-- Split a fixed-tape adaptive experiment at an actual round boundary,
passing the original transcript and projected vector to each continuation. -/
theorem runFrom_adaptive_splice (P : Prover) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (start count remaining : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (adaptiveParty next decision) P z start (count+remaining) history ψ =
      ∑ path : Path P start count,
        let leaf := adaptivePath P next start count path history ψ
        runFrom (adaptiveParty next decision) P z (start+count) remaining leaf.1 leaf.2 := by
  induction count generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (adaptiveParty next decision) P z start remaining history ψ
    simp
  | succ k ih =>
    let cont (s : Option (RoundStep P.n)) (a : Outcome s) :=
      runFrom (adaptiveParty next decision) P z (start+1) (k+remaining)
        (history++[(next history,reply s a)]) (response s (next history) ψ a)
    have hFirst : runFrom (adaptiveParty next decision) P z start ((k+1)+remaining) history ψ =
        ∑ a : Outcome P.steps[start]?, cont P.steps[start]? a := by
      rw [Nat.succ_add]
      simp only [runFrom,adaptiveParty,pow_zero,inv_one,one_mul]
      generalize h : P.steps[start]? = s
      cases s with
      | none =>
        change (∑ _ : Qubits 0, cont none ()) = ∑ _ : Unit, cont none ()
        simp
      | some s =>
        change (∑ _ : Qubits 0, ∑ a : Outcome (some s), cont (some s) a) =
          ∑ a : Outcome (some s), cont (some s) a
        simp
    rw [hFirst]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [cont,adaptivePath,show start+1+k = start+(k+1) by omega] using
      ih (start+1) (history++[(next history,reply P.steps[start]? a)]) (response P.steps[start]? (next history) ψ a)

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_StoppedDefect


set_option autoImplicit false

namespace QSampVerif

section Expansion

variable {R ι : Type*} {M : ι → Type*} {V : Type*} [LinearOrder ι]

/-- The input on a stopped expansion branch. On a low-defect branch every unmarked
expanded coordinate is ideal. On a branch that reached the cutoff, only coordinates
before the last defect are ideal, and later calls remain real. -/
noncomputable def stoppedDefectInput (indices S : Finset ι) (d : ℕ)
    (real ideal defect : ∀ i, M i) (i : ι) : M i :=
  if i ∈ S then defect i
  else if i ∈ indices ∧ (S.card < d ∨ ∃ j ∈ S, i < j) then ideal i else real i

private lemma cvqcPrivate6_stopped_subsets_insert (i : ι) (indices : Finset ι) (hi : i ∉ indices) (d : ℕ) :
    ((insert i indices).powerset.filter fun S => S.card ≤ d + 1) =
      (indices.powerset.filter fun S => S.card ≤ d + 1) ∪
        (indices.powerset.filter fun S => S.card ≤ d).image (insert i) := by
  rw [Finset.powerset_insert, Finset.filter_union]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hBound⟩
    have hiT := Finset.notMem_of_mem_powerset_of_notMem hT hi
    rw [Finset.card_insert_of_notMem hiT] at hBound
    exact ⟨T, ⟨hT, by omega⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hBound⟩, rfl⟩
    have hiT := Finset.notMem_of_mem_powerset_of_notMem hT hi
    rw [Finset.card_insert_of_notMem hiT]
    exact ⟨⟨T, hT, rfl⟩, by omega⟩

private lemma cvqcPrivate6_stopped_input_skip (i : ι) (indices S : Finset ι) (d : ℕ)
    (hlt : ∀ j ∈ indices, i < j) (hS : S ⊆ indices) (hCard : S.card ≤ d + 1)
    (real ideal defect : ∀ j, M j) :
    stoppedDefectInput (insert i indices) S (d + 1) real ideal defect =
      stoppedDefectInput indices S (d + 1) (Function.update real i (ideal i)) ideal defect := by
  have hi : i ∉ indices := fun h => (lt_irrefl _ (hlt _ h))
  have hiS : i ∉ S := fun h => hi (hS h)
  funext j
  by_cases hij : j = i
  · subst j
    have hStop : S.card < d + 1 ∨ ∃ j ∈ S, i < j := by
      by_cases hLess : S.card < d + 1
      · exact Or.inl hLess
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact Or.inr ⟨j, hj, hlt j (hS hj)⟩
    simp only [stoppedDefectInput, if_neg hiS, Finset.mem_insert_self, true_and, if_pos hStop,
      hi, false_and, if_false, Function.update_self]
  · simp [stoppedDefectInput, hij]

private lemma cvqcPrivate6_stopped_input_take (i : ι) (indices S : Finset ι) (d : ℕ)
    (hlt : ∀ j ∈ indices, i < j) (hS : S ⊆ indices)
    (real ideal defect : ∀ j, M j) :
    stoppedDefectInput (insert i indices) (insert i S) (d + 1) real ideal defect =
      stoppedDefectInput indices S d (Function.update real i (defect i)) ideal defect := by
  have hi : i ∉ indices := fun h => (lt_irrefl _ (hlt _ h))
  have hiS : i ∉ S := fun h => hi (hS h)
  funext j
  by_cases hij : j = i
  · subst j
    simp [stoppedDefectInput, hi, hiS]
  · by_cases hji : j ∈ indices
    · simp [stoppedDefectInput, hij, Finset.card_insert_of_notMem hiS, not_lt_of_gt (hlt _ hji)]
    · simp [stoppedDefectInput, hij, hji]

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [AddCommMonoid V] [Module R V]

/-- Chronological multilinear expansion that stops expanding a branch at its `d`th
defect. The sum ranges over all subsets of at most `d` defect positions exactly once.
This identity applies to a fixed score or acceptance filter included in the multilinear map. -/
theorem multilinear_stopped_defect_expansion (F : MultilinearMap R M V)
    (indices : Finset ι) (d : ℕ) (real ideal defect : ∀ i, M i)
    (hDecomp : ∀ i ∈ indices, real i = ideal i + defect i) :
    F real =
      ∑ S ∈ indices.powerset.filter (fun S => S.card ≤ d),
        F (stoppedDefectInput indices S d real ideal defect) := by
  classical
  induction indices using Finset.induction_on_min generalizing d real with
  | empty =>
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.card_empty, Nat.zero_le,
      if_true, Finset.sum_singleton]
    congr 1
  | insert i indices hlt ih =>
    have hi : i ∉ indices := fun h => lt_irrefl _ (hlt _ h)
    cases d with
    | zero =>
      have hOnly : ((insert i indices).powerset.filter fun S => S.card ≤ 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero,
          Finset.mem_singleton]
        exact ⟨And.right, fun h => by subst S; exact ⟨Finset.empty_subset _, rfl⟩⟩
      rw [hOnly, Finset.sum_singleton]
      congr 1
      funext j
      simp [stoppedDefectInput]
    | succ d =>
      let skip := Function.update real i (ideal i)
      let take := Function.update real i (defect i)
      have hSkip (j : ι) (hj : j ∈ indices) : skip j = ideal j + defect j := by
        simpa only [skip, Function.update_of_ne (hlt _ hj).ne'] using
          hDecomp j (Finset.mem_insert_of_mem hj)
      have hTake (j : ι) (hj : j ∈ indices) : take j = ideal j + defect j := by
        simpa only [take, Function.update_of_ne (hlt _ hj).ne'] using
          hDecomp j (Finset.mem_insert_of_mem hj)
      have hRoot : F real = F skip + F take := by
        have hr : Function.update real i (ideal i + defect i) = real := by
          rw [← hDecomp i (Finset.mem_insert_self _ _), Function.update_eq_self]
        rw [← hr]
        exact F.map_update_add real i (ideal i) (defect i)
      let A := indices.powerset.filter fun S => S.card ≤ d + 1
      let B := indices.powerset.filter fun S => S.card ≤ d
      have hA (S : Finset ι) (hS : S ∈ A) : S ⊆ indices ∧ S.card ≤ d + 1 := by
        simpa only [A, Finset.mem_filter, Finset.mem_powerset] using hS
      have hB (S : Finset ι) (hS : S ∈ B) : S ⊆ indices := by
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hDisjoint : Disjoint A (B.image (insert i)) := by
        apply Finset.disjoint_left.mpr
        intro S hS hSI
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSI
        exact hi ((hA _ hS).1 (Finset.mem_insert_self _ _))
      have hInj : Set.InjOn (insert i) (B : Set (Finset ι)) := by
        intro S hS T hT hEq
        have he := congrArg (fun U : Finset ι => U.erase i) hEq
        simpa only [Finset.erase_insert (fun h => hi (hB _ hS h)),
          Finset.erase_insert (fun h => hi (hB _ hT h))] using he
      rw [hRoot, ih (d + 1) skip hSkip, ih d take hTake, cvqcPrivate6_stopped_subsets_insert i indices hi d]
      rw [Finset.sum_union hDisjoint, Finset.sum_image hInj]
      congr 1
      · exact Finset.sum_congr rfl fun S hS => congrArg F
          (cvqcPrivate6_stopped_input_skip i indices S d hlt (hA _ hS).1 (hA _ hS).2 real ideal defect).symm
      · exact Finset.sum_congr rfl fun S hS => congrArg F
          (cvqcPrivate6_stopped_input_take i indices S d hlt (hB _ hS) real ideal defect).symm

/-- The stopped expansion splits into branches with fewer than `d` defects and a
remainder indexed by exactly `d` defects. -/
theorem multilinear_low_add_stopped_high (F : MultilinearMap R M V)
    (indices : Finset ι) (d : ℕ) (real ideal defect : ∀ i, M i)
    (hDecomp : ∀ i ∈ indices, real i = ideal i + defect i) :
    F real =
      (∑ S ∈ indices.powerset.filter (fun S => S.card < d),
        F (S.piecewise defect (indices.piecewise ideal real))) +
      ∑ S ∈ indices.powersetCard d, F (stoppedDefectInput indices S d real ideal defect) := by
  classical
  let cuts := indices.powerset.filter fun S => S.card ≤ d
  have hLow : cuts.filter (fun S => S.card < d) = indices.powerset.filter (fun S => S.card < d) := by
    ext S
    simp only [cuts, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩
  have hHigh : cuts.filter (fun S => ¬ S.card < d) = indices.powersetCard d := by
    ext S
    simp only [cuts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1, le_antisymm h.1.2 (le_of_not_gt h.2)⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, by simp [h.2]⟩
  rw [multilinear_stopped_defect_expansion _ _ _ _ _ _ hDecomp]
  change (∑ S ∈ cuts, F (stoppedDefectInput indices S d real ideal defect)) = _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun S : Finset ι => S.card < d), hLow, hHigh]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hCard := (Finset.mem_filter.mp hS).2
  apply congrArg F
  funext j
  simp [stoppedDefectInput, hCard, Finset.piecewise]

end Expansion

/-- The independent mark and family choices contribute a common factor times the
absolute coefficient of each branch. This is the source marking law before multiplying
by the conditional probability of its physical records. -/
theorem stopped_defect_mark_probability {ι : Type*} [DecidableEq ι]
    (indices S : Finset ι) (hS : S ⊆ indices) (r C : ℝ) (coeff : ι → ℝ) :
    (∏ i ∈ indices, if i ∈ S then r * (|coeff i| / C) else 1 - r) =
      (r ^ S.card * (1 - r) ^ (indices.card - S.card) / C ^ S.card) *
        |∏ i ∈ S, coeff i| := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS, ← Finset.sdiff_eq_filter,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_const, Finset.card_sdiff_of_subset hS, Finset.abs_prod]
  ring

/-- The parameter choice for the stopped remainder saturates the one-step condition,
and the part of the high-defect bound proportional to `exp H` is at most `exp(-2.64 d)`. -/
theorem stopped_high_defect_parameter_bound (K d : ℕ) (hd : 1 ≤ d) (hdK : d ≤ K)
    (C C₀ H : ℝ) (hC : 1 ≤ C) (hH : H ≤ (101 / 100 : ℝ) * d) :
    let β : ℝ := d / K
    let r := β / 2
    let s := 2 * Real.log (128 * C / β)
    let L := C₀ * (8192 * C ^ 2 / β - β / 2)
    0 ≤ s ∧ r * C₀ * (Real.exp s - 1) = L ∧
      (C ^ d * Real.exp (-s * d / 2) / (r ^ d * (1 - r) ^ (K - d))) * Real.exp H <
        Real.exp (-(264 / 100 : ℝ) * d) := by
  let β : ℝ := d / K
  let r := β / 2
  let A := 128 * C / β
  let s := 2 * Real.log A
  let L := C₀ * (8192 * C ^ 2 / β - β / 2)
  change 0 ≤ s ∧ r * C₀ * (Real.exp s - 1) = L ∧
    (C ^ d * Real.exp (-s * d / 2) / (r ^ d * (1 - r) ^ (K - d))) * Real.exp H <
      Real.exp (-(264 / 100 : ℝ) * d)
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hKPos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hCPos : 0 < C := by linarith
  have hβPos : 0 < β := div_pos hdPos hKPos
  have hβOne : β ≤ 1 := (div_le_one hKPos).mpr (by exact_mod_cast hdK)
  have hβK : β * (K : ℝ) = d := div_mul_cancel₀ _ hKPos.ne'
  have hrOne : 0 < 1 - r := by dsimp only [r]; linarith
  have hA : 1 ≤ A := (le_div_iff₀ hβPos).mpr (by linarith)
  have hAPos : 0 < A := by linarith
  have hExpS : Real.exp s = A ^ 2 := by
    rw [show s = (↑(2 : ℕ) : ℝ) * Real.log A by simp [s], Real.exp_nat_mul, Real.exp_log hAPos]
  have hExpHalf : Real.exp (-s / 2) = A⁻¹ := by
    rw [show -s / 2 = -Real.log A by dsimp only [s]; ring, Real.exp_neg, Real.exp_log hAPos]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hA), ?_, ?_⟩
  · rw [hExpS]
    dsimp only [r, A, L]
    field_simp [hβPos.ne']
    ring
  have hRatio : C * Real.exp (-s / 2) / r = 1 / 64 := by
    rw [hExpHalf]
    dsimp only [A, r]
    field_simp [hβPos.ne', hCPos.ne']
    ring
  have hLog : -Real.log (1 - r) ≤ r / (1 - r) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hrOne)
    rw [Real.log_inv] at h
    calc
      _ ≤ (1 - r)⁻¹ - 1 := h
      _ = _ := by field_simp [hrOne.ne']; ring
  have hTailRatio : ((K - d : ℕ) : ℝ) * r / (1 - r) ≤ (d : ℝ) / 2 := by
    apply (div_le_iff₀ hrOne).mpr
    rw [Nat.cast_sub hdK]
    dsimp only [r]
    nlinarith only [hβK, mul_nonneg hdPos.le hβPos.le]
  have hTail : -(↑(K - d : ℕ) : ℝ) * Real.log (1 - r) ≤ (d : ℝ) / 2 := by
    calc
      _ = ((K - d : ℕ) : ℝ) * (-Real.log (1 - r)) := by ring
      _ ≤ ((K - d : ℕ) : ℝ) * (r / (1 - r)) :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
      _ = ((K - d : ℕ) : ℝ) * r / (1 - r) := by ring
      _ ≤ _ := hTailRatio
  have hLog64 : (415 / 100 : ℝ) < Real.log 64 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    linarith only [Real.log_two_gt_d9]
  calc
    _ = (1 / 64 : ℝ) ^ d / (1 - r) ^ (K - d) * Real.exp H := by
      rw [show -s * d / 2 = (d : ℝ) * (-s / 2) by ring,
        Real.exp_nat_mul, ← mul_pow, div_mul_eq_div_div, ← div_pow, hRatio]
    _ = Real.exp (-(d : ℝ) * Real.log 64 - ↑(K - d) * Real.log (1 - r) + H) := by
      rw [Real.exp_add, Real.exp_sub, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 64), Real.exp_log hrOne, one_div, inv_pow]
    _ < _ := Real.exp_lt_exp.mpr (by
      nlinarith only [hTail, hH, mul_pos hdPos (sub_pos.mpr hLog64)])


/-- The stopped estimate keeps the geometric mean of the two physical
moments. This allows disjoint mark counts to share one total bound. -/
theorem stopped_defect_bound_of_physical_sides_geometric {ι V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (terms : Finset ι) (coeff : ι → ℝ) (X : ι → V) (pL pR bL bR : ι → ℝ)
    (d : ℕ) (s markFactor BL BR : ℝ) (hs : 0 ≤ s) (hFactor : 0 < markFactor) (hBL : 0 ≤ BL) (hBR : 0 ≤ BR)
    (hPL : ∀ j, 0 ≤ pL j) (hPR : ∀ j, 0 ≤ pR j)
    (hCross : ∀ j ∈ terms, ‖X j‖ ≤ Real.sqrt (pL j * pR j))
    (hFailures : ∀ j ∈ terms, (d : ℝ) ≤ bL j + bR j)
    (hLeft : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bL j) * pL j ≤ BL)
    (hRight : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bR j) * pR j ≤ BR) :
    ‖∑ j ∈ terms, coeff j • X j‖ ≤ Real.exp (-s * d / 2) / markFactor * Real.sqrt BL * Real.sqrt BR := by
  let u j := |coeff j| * Real.exp (s * bL j) * pL j
  let v j := |coeff j| * Real.exp (s * bR j) * pR j
  let t := Real.exp (-s * d / 2)
  have hu j : 0 ≤ u j := by dsimp only [u]; positivity [hPL j]
  have hv j : 0 ≤ v j := by dsimp only [v]; positivity [hPR j]
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hRoots (j : ι) : Real.sqrt (u j) * Real.sqrt (v j) =
      Real.exp (s * (bL j + bR j) / 2) * (|coeff j| * Real.sqrt (pL j * pR j)) := by
    calc
      _ = (Real.sqrt |coeff j| * Real.sqrt |coeff j|) *
          (Real.exp (s * bL j / 2) * Real.exp (s * bR j / 2)) *
          (Real.sqrt (pL j) * Real.sqrt (pR j)) := by
        dsimp only [u, v]
        rw [Real.sqrt_mul (by positivity : 0 ≤ |coeff j| * Real.exp (s * bL j)),
          Real.sqrt_mul (by positivity : 0 ≤ |coeff j| * Real.exp (s * bR j)),
          Real.sqrt_mul (abs_nonneg (coeff j)), Real.sqrt_mul (abs_nonneg (coeff j)),
          ← Real.exp_half, ← Real.exp_half]
        ring
      _ = _ := by
        rw [Real.mul_self_sqrt (abs_nonneg (coeff j)), ← Real.exp_add, ← Real.sqrt_mul (hPL j),
          show s * bL j / 2 + s * bR j / 2 = s * (bL j + bR j) / 2 by ring]
        ring
  have hTerm (j : ι) (hj : j ∈ terms) : |coeff j| * ‖X j‖ ≤ t * (Real.sqrt (u j) * Real.sqrt (v j)) := by
    have hScale : 1 ≤ t * Real.exp (s * (bL j + bR j) / 2) := by
      dsimp only [t]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left (hFailures j hj) hs]
    calc
      _ ≤ |coeff j| * Real.sqrt (pL j * pR j) :=
        mul_le_mul_of_nonneg_left (hCross j hj) (abs_nonneg _)
      _ ≤ (t * Real.exp (s * (bL j + bR j) / 2)) *
          (|coeff j| * Real.sqrt (pL j * pR j)) := le_mul_of_one_le_left (by positivity) hScale
      _ = _ := by rw [hRoots]; ring
  have hFactor_sum (f : ι → ℝ) : (∑ j ∈ terms, f j) * markFactor = ∑ j ∈ terms, markFactor * f j := by
    rw [mul_comm, Finset.mul_sum]
  have huBound : ∑ j ∈ terms, u j ≤ BL / markFactor := by
    apply (le_div_iff₀ hFactor).mpr
    rw [hFactor_sum]
    simpa only [u, mul_assoc] using hLeft
  have hvBound : ∑ j ∈ terms, v j ≤ BR / markFactor := by
    apply (le_div_iff₀ hFactor).mpr
    rw [hFactor_sum]
    simpa only [v, mul_assoc] using hRight
  calc
    _ ≤ ∑ j ∈ terms, |coeff j| * ‖X j‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le terms (fun j => coeff j • X j)
    _ ≤ ∑ j ∈ terms, t * (Real.sqrt (u j) * Real.sqrt (v j)) :=
      Finset.sum_le_sum hTerm
    _ ≤ t * (Real.sqrt (∑ j ∈ terms, u j) * Real.sqrt (∑ j ∈ terms, v j)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le terms hu hv) ht
    _ ≤ t * (Real.sqrt (BL / markFactor) * Real.sqrt (BR / markFactor)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt huBound) (Real.sqrt_le_sqrt hvBound)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht
    _ = _ := by
      rw [Real.sqrt_div hBL,Real.sqrt_div hBR,div_mul_div_comm,Real.mul_self_sqrt hFactor.le]
      dsimp only [t]
      ring

/-- The stopped high-defect estimate once a physical decomposition is supplied.
The side masses must dominate each cross term through the square-root bound, and each
branch must count at least `d` failures across the two sides. The common marking factor
converts both weighted sums into physical moments. -/
theorem stopped_defect_bound_of_physical_sides {ι V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (terms : Finset ι) (coeff : ι → ℝ) (X : ι → V) (pL pR bL bR : ι → ℝ)
    (d : ℕ) (s markFactor B : ℝ) (hs : 0 ≤ s) (hFactor : 0 < markFactor) (hB : 0 ≤ B)
    (hPL : ∀ j, 0 ≤ pL j) (hPR : ∀ j, 0 ≤ pR j)
    (hCross : ∀ j ∈ terms, ‖X j‖ ≤ Real.sqrt (pL j * pR j))
    (hFailures : ∀ j ∈ terms, (d : ℝ) ≤ bL j + bR j)
    (hLeft : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bL j) * pL j ≤ B)
    (hRight : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bR j) * pR j ≤ B) :
    ‖∑ j ∈ terms, coeff j • X j‖ ≤ Real.exp (-s * d / 2) / markFactor * B := by
  have h := stopped_defect_bound_of_physical_sides_geometric terms coeff X pL pR bL bR d s markFactor B B hs hFactor
    hB hB hPL hPR hCross hFailures hLeft hRight
  rw [mul_assoc,Real.mul_self_sqrt hB] at h
  exact h

end QSampVerif

end


