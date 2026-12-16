-- Prove2me | Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
-- name    : CVQC_QuantumCircuits_aa96dd9678
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:17:09.658499+00:00
-- url     : https://prove2.me/theorems/00e048b6-7b05-5502-b85d-c4a048b24bcc
-- title:
--   Quantum circuit approximation and protocol probability estimates
-- statement:
--   These declarations provide the probability and circuit estimates used by the classical verification protocol. The interaction model assigns a Born weight to every branch of an unnormalized state, and the output weights sum to that initial Born weight. The finite-kernel bounds show that total variation distance contracts under a common stochastic kernel and grows by at most the sum of the per-round errors when the kernels are perturbed. Sending the $2^k$ equally likely $k$-bit words cyclically to $n>0$ outcomes gives total variation error at most $n/(2\cdot 2^k)$ from the uniform law.
--
--   The circuit lemmas embed local operations into workspaces with spectator qubits, bound the output error caused by gate approximation, and realify a complex circuit with an additional two-valued coordinate. Summing over that coordinate recovers the original target output distribution exactly. The compiler ingredients also include dyadic ticket weights and their finite encodings, an integer square-root recurrence, and estimates for oblivious amplification. The pad downgrade and prover normalization lemmas control the representation of the preparation and interaction steps.
--
--   The remaining estimates track the grid, code and distillation parameters, the conditional ideal source, and reference weights of factorizable quantum operations. For positive reference operators, Cauchy–Schwarz bounds the cross terms by the corresponding diagonal weights. The tag-edge analysis bounds accepted weights in the tests used by the state-preparation soundness proof.
--
--   LeanCVQC source at the checked commit. [ApproximateUniform](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ApproximateUniform.lean) · [InteractionProbabilities](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_InteractionProbabilities.lean) · [SimulationError](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SimulationError.lean) · [CircuitApproximation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CircuitApproximation.lean) · [LocalGateEmbedding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_LocalGateEmbedding.lean) · [Realification](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Realification.lean) · [PadDowngrade](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PadDowngrade.lean) · [ProverNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProverNormalization.lean) · [DyadicTickets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicTickets.lean) · [TicketEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketEncoding.lean) · [DyadicRootRecurrence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicRootRecurrence.lean) · [NativeParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeParameters.lean) · [ObliviousAmplification](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ObliviousAmplification.lean) · [SecurityParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SecurityParameters.lean) · [IdealSource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_IdealSource.lean) · [PhysicalCrossTerms](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PhysicalCrossTerms.lean) · [FactorizableAttack](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FactorizableAttack.lean) · [TagEdge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TagEdge.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ApproximateUniform.lean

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

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Definitions.hex_03.hex_39.Def_QSampVerif_ClassicalVerifier
import Definitions.hex_7d.hex_2e.Def_QSampVerif_QDistinguisher
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_ca.hex_4d.Def_QSampVerif_TargetCircuit
import Definitions.hex_a4.hex_b8.Def_QSampVerif_updateCZ
import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Degree
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale
import Theorems.hex_77.hex_da.Thm_QSampVerif_protocolScale_exp_bound
import Theorems.hex_e9.hex_91.Thm_QSampVerif_polynomial_eval_le_exp_protocolScale


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ApproximateUniform


set_option autoImplicit false

namespace QSampVerif

/-- Assign equally likely tickets cyclically to the `n` outcomes. With `k` fair bits the
number of tickets is `2^k`. -/
def residueTicket {tickets n : ℕ} [NeZero n] (i : Fin tickets) : Fin n :=
  ⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private theorem cvqcPrivate1_block_index_lt {a n j : ℕ} (hj : j < n) (k : ℕ) :
    n * k + j < a ↔ k < a / n + if j < a % n then 1 else 0 := by
  have ha := Nat.div_add_mod a n
  by_cases h : k < a / n
  · have hBlocks := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hBlocks
    constructor
    · intro _
      exact h.trans_le (Nat.le_add_right _ _)
    · intro _
      omega
  by_cases he : k = a / n
  · rw [he]
    split <;> omega
  · have hk : (a / n).succ ≤ k := by omega
    have hBlocks := Nat.mul_le_mul_left n hk
    rw [Nat.mul_succ] at hBlocks
    have hr : a % n < n := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
    split <;> omega

/-- Each residue receives one ticket per whole block, plus one from the tail exactly when its
index is smaller than the remainder. -/
theorem card_residueTicket {a n : ℕ} [NeZero n] (j : Fin n) :
    Fintype.card {i : Fin a // residueTicket i = j} = a / n + if j.val < a % n then 1 else 0 := by
  let t := a / n + if j.val < a % n then 1 else 0
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hDecomp (i : {i : Fin a // residueTicket i = j}) :
      n * (i.val.val / n) + j.val = i.val.val := by
    have hResidue := congrArg Fin.val i.property
    change i.val.val % n = j.val at hResidue
    rw [← hResidue, Nat.div_add_mod]
  let e : {i : Fin a // residueTicket i = j} ≃ Fin t :=
    { toFun := fun i => ⟨i.val.val / n, (cvqcPrivate1_block_index_lt j.isLt _).mp
        (by rw [hDecomp i]; exact i.val.isLt)⟩
      invFun := fun k => ⟨⟨n * k.val + j.val, (cvqcPrivate1_block_index_lt j.isLt _).mpr k.isLt⟩,
        Fin.ext (by simp [residueTicket, Nat.mod_eq_of_lt j.isLt])⟩
      left_inv := fun i => Subtype.ext (Fin.ext (hDecomp i))
      right_inv := fun k => Fin.ext (by simp [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt]) }
  simpa [t] using Fintype.card_congr e

private theorem cvqcPrivate1_residue_probability_error {a n : ℕ} [NeZero n] (ha : 0 < a) (j : Fin n) :
    |(Fintype.card {i : Fin a // residueTicket i = j} : ℝ) / a - 1 / n| ≤ 1 / a := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hDecomp : (n : ℝ) * ((a / n : ℕ) : ℝ) + (a % n : ℕ) = a := by
    exact_mod_cast Nat.div_add_mod a n
  have hRem : ((a % n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt a hn
  have hFloorLo : ((a / n : ℕ) : ℝ) ≤ (a : ℝ) / n := Nat.cast_div_le
  have hFloorHi : (a : ℝ) / n < ((a / n : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hnR).mpr
    linarith only [hDecomp, hRem]
  rw [show (Fintype.card {i : Fin a // residueTicket i = j} : ℝ) / a - 1 / n =
    ((Fintype.card {i : Fin a // residueTicket i = j} : ℝ) - (a : ℝ) / n) / a by
      field_simp, abs_div, abs_of_pos haR]
  apply div_le_div_of_nonneg_right _ haR.le
  rw [card_residueTicket]
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Using `k` fair bits and reducing their ticket number modulo `n` approximates the uniform
distribution on `n` outcomes in total variation by at most `n / (2 · 2^k)`. -/
theorem residueTicket_totalVariation_le (k n : ℕ) [NeZero n] :
    (1 / 2 : ℝ) * (∑ j : Fin n,
      |(Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} : ℝ) / (2 ^ k : ℕ) - 1 / n|) ≤
      (n : ℝ) / (2 * 2 ^ k) := by
  have hPos : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin n, (1 / ((2 ^ k : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => cvqcPrivate1_residue_probability_error hPos j
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_pow, div_eq_mul_inv, mul_comm, mul_left_comm]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_InteractionProbabilities


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The total Born weight of an unnormalized state vector. -/
noncomputable def bornWeight {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ y, ‖ψ y‖ ^ 2

private lemma cvqcPrivate2_bornWeight_runLayered {n : ℕ} (c : Layered n) (ψ : QState n) :
    bornWeight (runLayered c ψ) = bornWeight ψ :=
  runLayered_preserves_born_weight c ψ

/-- Loading a classical message permutes the basis and preserves Born weight. -/
theorem bornWeight_loadX {n : ℕ} (w : List (Fin n)) (m : Str) (ψ : QState n) :
    bornWeight (loadX w m ψ) = bornWeight ψ := by
  let flip (y : Qubits n) : Qubits n := fun i => xor (y i) (xmask w m i)
  have hflip : Function.Involutive flip := by
    intro y
    funext i
    change xor (xor (y i) (xmask w m i)) (xmask w m i) = y i
    cases y i <;> cases xmask w m i <;> rfl
  exact Fintype.sum_equiv hflip.toPerm _ _ (fun _ => rfl)

/-- The outcome of reading the listed wires is unique for every basis state. -/
theorem bornWeight_sum_project {n : ℕ} (w : List (Fin n)) (ψ : QState n) :
    ∑ a : Qubits w.length, bornWeight (project w a ψ) = bornWeight ψ := by
  simp only [bornWeight, project]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let a : Qubits w.length := fun j => y (w.get j)
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro b _ hb
    have h : ¬ ∀ j : Fin w.length, y (w.get j) = b j :=
      fun h => hb (funext h).symm
    simp only [if_neg h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · simp

/-- The initial basis vector is normalized. -/
theorem bornWeight_zeroState (n : ℕ) : bornWeight (zeroState n) = 1 := by
  classical
  simp [bornWeight, zeroState, apply_ite, ite_pow]

private lemma cvqcPrivate2_uniform_average_const (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, x = x := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀
      (by positivity : (2 : ℝ) ^ n ≠ 0)]

/-- The probabilities of all possible output strings, including rejection, sum to the
weight of the incoming state. -/
theorem runFrom_hasSum (A : ClassicalParty) (P : Prover)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    HasSum (fun z => runFrom A P z i k tr ψ) (bornWeight ψ) := by
  induction k generalizing i tr ψ with
  | zero =>
    simpa only [runFrom, mul_ite, mul_one, mul_zero, bornWeight, eq_comm] using
      hasSum_ite_eq (A.out tr) (bornWeight ψ)
  | succ k ih =>
    rw [← cvqcPrivate2_uniform_average_const (A.coins tr) (bornWeight ψ)]
    simp only [runFrom]
    refine (hasSum_sum ?_).mul_left _
    intro r _
    cases h : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [← bornWeight_loadX s.inW (padEnc (A.msg tr r)) ψ,
        ← cvqcPrivate2_bornWeight_runLayered s.circ, ← bornWeight_sum_project s.outW]
      exact hasSum_sum fun a _ => ih _ _ _

theorem runFrom_nonneg (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    0 ≤ runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero =>
    rw [runFrom]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by split <;> positivity)
  | succ k ih =>
    rw [runFrom]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
    split
    · exact ih _ _ _
    · exact Finset.sum_nonneg fun a _ => ih _ _ _

/-- The output of the verifier is a normalized distribution. -/
theorem outDist_hasSum (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    HasSum (outDist V P lam C) 1 := by
  let x := commonInput lam C
  rw [← cvqcPrivate2_uniform_average_const (V.coinLen x) (1 : ℝ)]
  unfold outDist
  refine (hasSum_sum fun r _ => ?_).mul_left _
  rw [← bornWeight_zeroState P.n]
  exact runFrom_hasSum _ _ _ _ _ _

theorem outDist_nonneg (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (z : Option Str) : 0 ≤ outDist V P lam C z := by
  unfold outDist runParty
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => runFrom_nonneg _ _ _ _ _ _ _)

/-- Sum the accepted branches of a distribution and its rejection atom. -/
theorem hasSum_option_real {α : Type*} (f : Option α → ℝ) {s : ℝ}
    (hs : HasSum (fun a => f (some a)) s) :
    HasSum f (s + f none) := by
  let e := Equiv.optionEquivSumPUnit.{0} α
  have hn : HasSum (fun _ : PUnit.{1} => f none) (f none) := hasSum_unique _
  have h : HasSum (fun x => f (e.symm x)) (s + f none) := hs.sum hn
  exact e.symm.hasSum_iff.mp h

/-- The accepted and rejected probabilities exhaust the verifier output distribution. -/
theorem acceptProb_add_reject (V : ClassicalVerifier) (P : Prover) (lam : ℕ)
    (C : TargetCircuit) : acceptProb V P lam C + outDist V P lam C none = 1 := by
  have h := outDist_hasSum V P lam C
  have h_some := h.summable.comp_injective (Option.some_injective Str)
  exact (hasSum_option_real (outDist V P lam C) h_some.hasSum).unique h

theorem acceptProb_bounds (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    0 ≤ acceptProb V P lam C ∧ acceptProb V P lam C ≤ 1 := by
  refine ⟨tsum_nonneg fun s => outDist_nonneg V P lam C (some s), ?_⟩
  linarith [acceptProb_add_reject V P lam C, outDist_nonneg V P lam C none]

theorem TargetCircuit.outputDist_nonneg (C : TargetCircuit) (y : Qubits C.outW.length) :
    0 ≤ C.outputDist y :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem TargetCircuit.sum_outputDist (C : TargetCircuit) : ∑ y, C.outputDist y = 1 := by
  let ψ := runLayered C.circ (zeroState C.n)
  have h (y : Qubits C.outW.length) : C.outputDist y = bornWeight (project C.outW y ψ) := by
    unfold TargetCircuit.outputDist bornWeight project
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp_all [ψ]
  simp only [h, bornWeight_sum_project, ψ, cvqcPrivate2_bornWeight_runLayered, bornWeight_zeroState]

theorem TargetCircuit.pushSome_nonneg (C : TargetCircuit) (z : Option Str) : 0 ≤ C.pushSome z := by
  cases z with
  | none => exact le_rfl
  | some s =>
    exact Finset.sum_nonneg fun y _ => by
      split
      · exact C.outputDist_nonneg y
      · exact le_rfl

theorem TargetCircuit.pushSome_hasSum_some (C : TargetCircuit) :
    HasSum (fun s => C.pushSome (some s)) 1 := by
  change HasSum (fun s => ∑ y : Qubits C.outW.length,
    if List.ofFn y = s then C.outputDist y else 0) 1
  rw [← C.sum_outputDist]
  exact hasSum_sum fun y _ => by
    simpa only [eq_comm] using hasSum_ite_eq (List.ofFn y) (C.outputDist y)

/-- The target's Born distribution on verifier outputs is normalized. -/
theorem TargetCircuit.pushSome_hasSum (C : TargetCircuit) : HasSum C.pushSome 1 := by
  simpa only [TargetCircuit.pushSome, add_zero] using
    hasSum_option_real C.pushSome C.pushSome_hasSum_some

/-- The ideal experiment has exactly the same rejection probability as the interaction. -/
theorem idealDist_none (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    idealDist V P lam C none = outDist V P lam C none := by
  change 1 - acceptProb V P lam C = outDist V P lam C none
  linarith [acceptProb_add_reject V P lam C]

/-- The ideal experiment also gives a normalized distribution. -/
theorem idealDist_hasSum (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    HasSum (idealDist V P lam C) 1 := by
  have h := hasSum_option_real (idealDist V P lam C)
    (C.pushSome_hasSum_some.mul_left (acceptProb V P lam C))
  simpa only [idealDist, mul_one, add_sub_cancel] using h

theorem idealDist_nonneg (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (z : Option Str) : 0 ≤ idealDist V P lam C z := by
  cases z with
  | none => simpa only [idealDist_none] using outDist_nonneg V P lam C none
  | some s => exact mul_nonneg (acceptProb_bounds V P lam C).1 (C.pushSome_nonneg (some s))

/-- Gates and input loading are norm preserving, so the outcome of a distinguisher is an effect
on the classical output alphabet. -/
theorem QDistinguisher.accept_bounds (D : QDistinguisher) (z : Option Str) :
    0 ≤ D.accept z ∧ D.accept z ≤ 1 := by
  let ψ := runLayered D.circ (loadX D.inW (padEnc (encOpt z)) (zeroState D.n))
  change 0 ≤ (∑ y, if y D.outWire then ‖ψ y‖ ^ 2 else 0) ∧ _
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  calc
    _ ≤ bornWeight ψ := Finset.sum_le_sum fun _ _ => by
      split
      · exact le_rfl
      · positivity
    _ = 1 := by
      simp only [ψ, cvqcPrivate2_bornWeight_runLayered, bornWeight_loadX, bornWeight_zeroState]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SimulationError


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Total variation on a finite alphabet. -/
noncomputable def finiteTvDist {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |μ x - ν x|

/-- The output weights when a kernel is applied to input weights. -/
noncomputable def applyFiniteKernel {α β : Type*} [Fintype α]
    (μ : α → ℝ) (K : α → β → ℝ) : β → ℝ :=
  fun y => ∑ x, μ x * K x y

private lemma cvqcPrivate3_finiteTvDist_triangle {α : Type*} [Fintype α] (μ ν ξ : α → ℝ) :
    finiteTvDist μ ξ ≤ finiteTvDist μ ν + finiteTvDist ν ξ := by
  unfold finiteTvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => abs_sub_le (μ x) (ν x) (ξ x)) (by norm_num)

private lemma cvqcPrivate3_applyFiniteKernel_nonneg {α β : Type*} [Fintype α]
    {μ : α → ℝ} {K : α → β → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    ∀ y, 0 ≤ applyFiniteKernel μ K y :=
  fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hK x y)

private lemma cvqcPrivate3_sum_applyFiniteKernel {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) {K : α → β → ℝ} (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, applyFiniteKernel μ K y = ∑ x, μ x := by
  simp only [applyFiniteKernel]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK, mul_one]

/-- A stochastic kernel cannot increase total variation, including when the state is an entire
transcript on which the next transition may depend. -/
theorem finiteTvDist_applyFiniteKernel_le {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : α → ℝ) (K : α → β → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hNorm : ∀ x, ∑ y, K x y = 1) :
    finiteTvDist (applyFiniteKernel μ K) (applyFiniteKernel ν K) ≤ finiteTvDist μ ν := by
  unfold finiteTvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |μ x - ν x| * K x y := by
      apply Finset.sum_le_sum
      intro y _
      simp only [applyFiniteKernel, ← Finset.sum_sub_distrib, ← sub_mul]
      simpa only [abs_mul, abs_of_nonneg (hK _ _)] using
        Finset.abs_sum_le_sum_abs (fun x => (μ x - ν x) * K x y) Finset.univ
    _ = ∑ x, |μ x - ν x| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hNorm, mul_one]

private lemma cvqcPrivate3_finiteTvDist_replaceKernel_le {α β : Type*} [Fintype α] [Fintype β]
    (ν : α → ℝ) (K L : α → β → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    finiteTvDist (applyFiniteKernel ν K) (applyFiniteKernel ν L) ≤
      ∑ x, ν x * finiteTvDist (K x) (L x) := by
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ y, ∑ x, ν x * |K x y - L x y| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      simp only [applyFiniteKernel, ← Finset.sum_sub_distrib, ← mul_sub]
      simpa only [abs_mul, abs_of_nonneg (hν _)] using
        Finset.abs_sum_le_sum_abs (fun x => ν x * (K x y - L x y)) Finset.univ
    _ = _ := by
      rw [Finset.sum_comm]
      conv_lhs =>
        simp only [← Finset.mul_sum]
        rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- An input error and a uniform per-state transition error add over one adaptive round. -/
theorem finiteTvDist_adaptive_round_le {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : α → ℝ) (K L : α → β → ℝ) (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1)
    (ε : ℝ) (hError : ∀ x, finiteTvDist (K x) (L x) ≤ ε) :
    finiteTvDist (applyFiniteKernel μ K) (applyFiniteKernel ν L) ≤ finiteTvDist μ ν + ε := by
  refine (cvqcPrivate3_finiteTvDist_triangle _ (applyFiniteKernel ν K) _).trans (add_le_add
    (finiteTvDist_applyFiniteKernel_le μ ν K hK hKNorm)
    ((cvqcPrivate3_finiteTvDist_replaceKernel_le ν K L hν).trans ?_))
  calc
    _ ≤ ∑ x, ν x * ε := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hError x) (hν x)
    _ = ε := by rw [← Finset.sum_mul, hνNorm, one_mul]

/-- Propagate input weights through a sequence of adaptive finite-state transitions. The state
type may grow as the history grows. -/
noncomputable def runFiniteKernels {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ : State 0 → ℝ) (K : (i : ℕ) → State i → State (i + 1) → ℝ) :
    (r : ℕ) → State r → ℝ
  | 0 => μ
  | r + 1 => applyFiniteKernel (runFiniteKernels μ K r) (K r)

private lemma cvqcPrivate3_runFiniteKernels_distribution {State : ℕ → Type*} [∀ i, Fintype (State i)]
    {ν : State 0 → ℝ} {L : (i : ℕ) → State i → State (i + 1) → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1) (r : ℕ) :
    (∀ x, 0 ≤ runFiniteKernels ν L r x) ∧ (∑ x, runFiniteKernels ν L r x = 1) := by
  induction r with
  | zero => exact ⟨hν, hνNorm⟩
  | succ r ih =>
    exact ⟨cvqcPrivate3_applyFiniteKernel_nonneg ih.1 (hL r),
      (cvqcPrivate3_sum_applyFiniteKernel (runFiniteKernels ν L r) (hLNorm r)).trans ih.2⟩

/-- Adaptive rounds accumulate at most the sum of their total variation errors. -/
theorem finiteTvDist_adaptive_run_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ ν : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (ε : ℕ → ℝ) (hError : ∀ i x, finiteTvDist (K i x) (L i x) ≤ ε i) (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels ν L r) ≤
      finiteTvDist μ ν + ∑ i ∈ Finset.range r, ε i := by
  induction r with
  | zero => simp [runFiniteKernels]
  | succ r ih =>
    obtain ⟨hνr, hνrNorm⟩ := cvqcPrivate3_runFiniteKernels_distribution hν hνNorm hL hLNorm r
    rw [runFiniteKernels, runFiniteKernels, Finset.sum_range_succ, ← add_assoc]
    exact (finiteTvDist_adaptive_round_le _ _ _ _ hνr hνrNorm (hK r) (hKNorm r)
      (ε r) (hError r)).trans (add_le_add ih le_rfl)

/-- The per-state errors can be charged against the original path marginals. This lets the
counter comparison in Section 12 charge rare events by their original probability. -/
theorem finiteTvDist_adaptive_run_weighted_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ ν : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels ν L r) ≤
      finiteTvDist μ ν + ∑ i ∈ Finset.range r,
        ∑ x, runFiniteKernels μ K i x * finiteTvDist (K i x) (L i x) := by
  induction r with
  | zero => simp [runFiniteKernels]
  | succ r ih =>
    let μr := runFiniteKernels μ K r
    let νr := runFiniteKernels ν L r
    have hμr : ∀ x, 0 ≤ μr x := (cvqcPrivate3_runFiniteKernels_distribution hμ hμNorm hK hKNorm r).1
    rw [runFiniteKernels, runFiniteKernels, Finset.sum_range_succ, ← add_assoc]
    apply (cvqcPrivate3_finiteTvDist_triangle _ (applyFiniteKernel μr (L r)) _).trans
    rw [add_comm (finiteTvDist (applyFiniteKernel μr (K r)) _)]
    exact add_le_add ((finiteTvDist_applyFiniteKernel_le μr νr (L r) (hL r) (hLNorm r)).trans ih)
      (cvqcPrivate3_finiteTvDist_replaceKernel_le μr (K r) (L r) hμr)

private theorem cvqcPrivate3_finiteTvDist_le_one {α : Type*} [Fintype α] (μ ν : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1) : finiteTvDist μ ν ≤ 1 := by
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ x, (μ x + ν x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun x _ => (abs_le.mpr ⟨by linarith [hμ x], by linarith [hν x]⟩)
    _ = 1 := by rw [Finset.sum_add_distrib, hμNorm, hνNorm]; norm_num

/-- For two processes with the same initial law, the terminal error is bounded by the sum of
the common-state transition errors and the original probability mass of the rare states. -/
theorem finiteTvDist_rare_transition_run_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (rare : (i : ℕ) → Finset (State i)) (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hRate : ∀ i x, x ∉ rare i → finiteTvDist (K i x) (L i x) ≤ ε i) (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels μ L r) ≤
      ∑ i ∈ Finset.range r, (ε i + ∑ x ∈ rare i, runFiniteKernels μ K i x) := by
  classical
  refine (finiteTvDist_adaptive_run_weighted_le μ μ K L hμ hμNorm hK hKNorm hL hLNorm r).trans ?_
  have hInitial : finiteTvDist μ μ = 0 := by simp [finiteTvDist]
  rw [hInitial, zero_add]
  apply Finset.sum_le_sum
  intro i _
  let μi := runFiniteKernels μ K i
  obtain ⟨hNonneg, hNorm⟩ := cvqcPrivate3_runFiniteKernels_distribution hμ hμNorm hK hKNorm i
  calc
    _ ≤ ∑ x, μi x * (ε i + if x ∈ rare i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hNonneg x)
      by_cases hx : x ∈ rare i
      · simp only [hx, if_true]
        exact (cvqcPrivate3_finiteTvDist_le_one _ _ (hK i x) (hKNorm i x) (hL i x) (hLNorm i x)).trans
          (le_add_of_nonneg_left (hε i))
      · simpa [hx] using hRate i x hx
    _ = ε i + ∑ x ∈ rare i, μi x := by
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
      change (∑ x, runFiniteKernels μ K i x) * ε i + _ = _
      rw [hNorm, one_mul]

/-- Replacing a uniform draw with a fixed number of fair bits incurs only the ticket bound,
even when each sampled outcome has its own subsequent stochastic transition. -/
theorem finiteTvDist_after_residueTicket_le {β : Type*} [Fintype β] (k n : ℕ) [NeZero n]
    (K : Fin n → β → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1) :
    finiteTvDist
      (applyFiniteKernel
        (fun j => (Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} : ℝ) / (2 ^ k : ℕ)) K)
      (applyFiniteKernel (fun _ => 1 / n) K) ≤ (n : ℝ) / (2 * 2 ^ k) :=
  (finiteTvDist_applyFiniteKernel_le _ _ K hK hKNorm).trans (residueTicket_totalVariation_le k n)

theorem hasSum_read_history {α : Type*} [Fintype α]
    (read : α → Option Str) (μ : α → ℝ) :
    HasSum (fun z => ∑ x, if read x = z then μ x else 0) (∑ x, μ x) := by
  exact hasSum_sum fun x _ => by
    simpa only [eq_comm] using hasSum_ite_eq (read x) (μ x)

/-- Reading a finite history as a verifier output cannot increase total variation. -/
theorem tvDist_read_history_le {α : Type*} [Fintype α]
    (read : α → Option Str) (μ ν : α → ℝ) :
    tvDist (fun z => ∑ x, if read x = z then μ x else 0)
      (fun z => ∑ x, if read x = z then ν x else 0) ≤ finiteTvDist μ ν := by
  let d (z : Option Str) :=
    |(∑ x, if read x = z then μ x else 0) - (∑ x, if read x = z then ν x else 0)|
  let g (z : Option Str) := ∑ x, if read x = z then |μ x - ν x| else 0
  have hSum : HasSum g (∑ x, |μ x - ν x|) := hasSum_read_history read (fun x => |μ x - ν x|)
  have hPoint (z : Option Str) : d z ≤ g z := by
    unfold d g
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    split_ifs <;> simp
  have hd := Summable.of_nonneg_of_le (fun z => abs_nonneg _) hPoint hSum.summable
  change (1 / 2 : ℝ) * (∑' z, d z) ≤ (1 / 2 : ℝ) * ∑ x, |μ x - ν x|
  rw [← hSum.tsum_eq]
  exact mul_le_mul_of_nonneg_left (hd.tsum_le_tsum hPoint hSum.summable) (by norm_num)

private lemma cvqcPrivate3_summable_bounded_product {α : Type*} {μ f : α → ℝ} (hμ : Summable μ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Summable (fun x => μ x * f x) := by
  apply summable_abs_iff.mp
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
    rw [abs_mul, mul_comm |μ x|]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) (hμ.abs.mul_left B)

/-- A test with values in `[0, 1]` changes its acceptance probability by at most total variation. -/
theorem abs_test_expectation_sub_le_tvDist {μ ν : Option Str → ℝ} (f : Option Str → ℝ)
    (hμ : HasSum μ 1) (hν : HasSum ν 1) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    |∑' z, μ z * f z - ∑' z, ν z * f z| ≤ tvDist μ ν := by
  let d (z : Option Str) := μ z - ν z
  have hd : Summable d := hμ.summable.sub hν.summable
  have hdZero : ∑' z, d z = 0 := by
    dsimp only [d]
    rw [hμ.summable.tsum_sub hν.summable, hμ.tsum_eq, hν.tsum_eq, sub_self]
  have hfAbs (z : Option Str) : |f z| ≤ 1 := (abs_of_nonneg (hf z).1).trans_le (hf z).2
  have hCentered (z : Option Str) : |f z - (1 / 2 : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [(hf z).1, (hf z).2]
  have hSub := (cvqcPrivate3_summable_bounded_product hμ.summable hfAbs).tsum_sub
      (cvqcPrivate3_summable_bounded_product hν.summable hfAbs)
  simp only [← sub_mul] at hSub
  have hShift : (∑' z, d z * (f z - 1 / 2)) = ∑' z, d z * f z := by
    simp only [mul_sub, (cvqcPrivate3_summable_bounded_product hd hfAbs).tsum_sub (hd.mul_right _),
      hd.tsum_mul_right, hdZero, zero_mul, sub_zero]
  rw [← hSub]
  change |∑' z, d z * f z| ≤ _
  rw [← hShift, ← Real.norm_eq_abs]
  have hBound : HasSum (fun z => (1 / 2 : ℝ) * |d z|)
      ((1 / 2 : ℝ) * ∑' z, |d z|) := hd.abs.hasSum.mul_left _
  exact tsum_of_norm_bounded hBound fun z => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm |d z|]
    exact mul_le_mul_of_nonneg_right (hCentered z) (abs_nonneg _)

theorem abs_reject_sub_le_tvDist {μ ν : Option Str → ℝ} (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    |μ none - ν none| ≤ tvDist μ ν := by
  have h := abs_test_expectation_sub_le_tvDist (fun z => if z = none then 1 else 0)
    hμ hν (fun z => by split <;> norm_num)
  simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq] using h

theorem advantage_le_tvDist (D : QDistinguisher) {μ ν : Option Str → ℝ}
    (hμ : HasSum μ 1) (hν : HasSum ν 1) : advantage D μ ν ≤ tvDist μ ν :=
  abs_test_expectation_sub_le_tvDist D.accept hμ hν D.accept_bounds

/-- Preserve rejection and independently resample each accepted output from the target law.
This also applies to experiments that use exact uniform draws. -/
noncomputable def resampledDist (C : TargetCircuit) (μ : Option Str → ℝ) : Option Str → ℝ
  | none => μ none
  | some s => (1 - μ none) * C.pushSome (some s)

theorem idealDist_eq_resampledDist (V : ClassicalVerifier) (P : Prover) (lam : ℕ)
    (C : TargetCircuit) : idealDist V P lam C = resampledDist C (outDist V P lam C) := by
  funext z
  cases z with
  | none => exact idealDist_none V P lam C
  | some s =>
    simp only [idealDist, resampledDist]
    rw [show acceptProb V P lam C = 1 - outDist V P lam C none by
      linarith [acceptProb_add_reject V P lam C]]

private theorem cvqcPrivate3_resampledDist_hasSum (C : TargetCircuit) (μ : Option Str → ℝ) :
    HasSum (resampledDist C μ) 1 := by
  have h := hasSum_option_real (resampledDist C μ)
    (C.pushSome_hasSum_some.mul_left (1 - μ none))
  simpa only [resampledDist, mul_one, sub_add_cancel] using h

/-- The ideal experiments differ only through the change in rejection probability. -/
theorem tvDist_resampledDist_eq_reject_difference (C : TargetCircuit) (μ ν : Option Str → ℝ) :
    tvDist (resampledDist C μ) (resampledDist C ν) = |μ none - ν none| := by
  let r := |μ none - ν none|
  have hAcceptEq : (1 - μ none) - (1 - ν none) = -(μ none - ν none) := by ring
  have hAccept (s : Str) :
      |resampledDist C μ (some s) - resampledDist C ν (some s)| =
        r * C.pushSome (some s) := by
    simp only [resampledDist, ← sub_mul, hAcceptEq, abs_mul, abs_neg,
      abs_of_nonneg (C.pushSome_nonneg (some s)), r]
  let d (z : Option Str) := |resampledDist C μ z - resampledDist C ν z|
  have hSum : HasSum d (r + r) := by
    change HasSum d (r + d none)
    apply hasSum_option_real
    simpa only [d, hAccept, mul_one] using C.pushSome_hasSum_some.mul_left r
  change (1 / 2 : ℝ) * (∑' z, d z) = r
  rw [hSum.tsum_eq]
  ring

private lemma cvqcPrivate3_advantage_triangle (D : QDistinguisher) (μ ν ξ : Option Str → ℝ) :
    advantage D μ ξ ≤ advantage D μ ν + advantage D ν ξ :=
  abs_sub_le _ _ _

/-- When replacing the compiled target by the original target, the sample-or-reject ideal
changes by exactly the acceptance mass times the target sampling error. -/
theorem tvDist_resampledDist_change_target (C C' : TargetCircuit) (μ : Option Str → ℝ) :
    tvDist (resampledDist C' μ) (resampledDist C μ) =
      |1 - μ none| * tvDist C'.pushSome C.pushSome := by
  have hPoint : (fun z => |resampledDist C' μ z - resampledDist C μ z|) =
      fun z => |1 - μ none| * |C'.pushSome z - C.pushSome z| := by
    funext z
    cases z <;> simp [resampledDist, TargetCircuit.pushSome, ← mul_sub, abs_mul]
  rw [tvDist, hPoint, tsum_mul_left, tvDist]
  ring

/-- Changing from the compiled ideal law to the original ideal law contributes at most
the target's compilation error to distinguishing advantage. -/
theorem advantage_change_target_le (D : QDistinguisher) (C C' : TargetCircuit)
    (μ : Option Str → ℝ) (hReject : μ none ∈ Set.Icc 0 1) :
    advantage D μ (resampledDist C μ) ≤
      advantage D μ (resampledDist C' μ) + tvDist C'.pushSome C.pushSome := by
  refine (cvqcPrivate3_advantage_triangle D μ (resampledDist C' μ) (resampledDist C μ)).trans ?_
  apply add_le_add le_rfl
  refine (advantage_le_tvDist D (cvqcPrivate3_resampledDist_hasSum C' μ) (cvqcPrivate3_resampledDist_hasSum C μ)).trans ?_
  rw [tvDist_resampledDist_change_target, abs_of_nonneg (sub_nonneg.mpr hReject.2)]
  exact mul_le_of_le_one_left (by unfold tvDist; positivity) (by linarith [hReject.1])

/-- Finite-precision randomness contributes at most twice its output TV error to soundness,
because it changes both the real distribution and the acceptance-dependent ideal experiment. -/
theorem advantage_approximate_output_le (D : QDistinguisher) (C : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    advantage D μ (resampledDist C μ) ≤
      advantage D ν (resampledDist C ν) + 2 * tvDist μ ν := by
  let Iμ := resampledDist C μ
  let Iν := resampledDist C ν
  have hReal : advantage D μ ν ≤ tvDist μ ν := advantage_le_tvDist D hμ hν
  have hIdeal : advantage D Iν Iμ ≤ tvDist μ ν := by
    refine (advantage_le_tvDist D (cvqcPrivate3_resampledDist_hasSum C ν) (cvqcPrivate3_resampledDist_hasSum C μ)).trans ?_
    rw [tvDist_resampledDist_eq_reject_difference, abs_sub_comm]
    exact abs_reject_sub_le_tvDist hμ hν
  calc
    _ ≤ advantage D μ ν + (advantage D ν Iν + advantage D Iν Iμ) :=
      (cvqcPrivate3_advantage_triangle D μ ν Iμ).trans (add_le_add le_rfl (cvqcPrivate3_advantage_triangle D ν Iν Iμ))
    _ ≤ _ := by linarith only [hReal, hIdeal]

/-- Transfer soundness from an exact-randomness experiment to the implemented verifier. -/
theorem advantage_approximate_protocol_le
    (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {ν : Option Str → ℝ} (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (resampledDist C ν) + 2 * tvDist (outDist V P lam C) ν := by
  rw [idealDist_eq_resampledDist]
  exact advantage_approximate_output_le D C (outDist_hasSum V P lam C) hν

/-- Transfer correctness from the exact-randomness output to the implemented output. -/
theorem tvDist_approximate_output_le (C : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : Summable μ) (hν : Summable ν) :
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν C.pushSome := by
  have hQ := C.pushSome_hasSum.summable
  have hLeft := (hμ.sub hν).abs
  have hRight := (hν.sub hQ).abs
  unfold tvDist
  rw [← mul_add, ← hLeft.tsum_add hRight]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hμ.sub hQ).abs.tsum_le_tsum
    (fun z => abs_sub_le (μ z) (ν z) (C.pushSome z)) (hLeft.add hRight)

/-- The exact-randomness analysis may use the compiled target. When passing to the
implemented protocol and the original target, soundness pays twice the implementation TV
error and once the compilation TV error. -/
theorem advantage_implementation_and_compilation_le (D : QDistinguisher)
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C C' : TargetCircuit)
    {ν : Option Str → ℝ} (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (resampledDist C' ν) + 2 * tvDist (outDist V P lam C) ν +
        tvDist C'.pushSome C.pushSome := by
  let μ := outDist V P lam C
  have hReject : μ none ∈ Set.Icc 0 1 := by
    refine ⟨outDist_nonneg V P lam C none, ?_⟩
    change outDist V P lam C none ≤ 1
    linarith [(acceptProb_bounds V P lam C).1, acceptProb_add_reject V P lam C]
  rw [idealDist_eq_resampledDist]
  exact (advantage_change_target_le D C C' μ hReject).trans
    (add_le_add (advantage_approximate_output_le D C' (outDist_hasSum V P lam C) hν) le_rfl)

/-- In the honest case the two approximation errors enter the target TV bound additively. -/
theorem tvDist_implementation_and_compilation_le (C C' : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : Summable μ) (hν : Summable ν) :
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν C'.pushSome + tvDist C'.pushSome C.pushSome := by
  exact (tvDist_approximate_output_le C hμ C'.pushSome_hasSum.summable).trans
    (add_le_add (tvDist_approximate_output_le C' hμ hν) le_rfl)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CircuitApproximation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The computational-basis Born laws of normalized amplitude vectors are within their
Euclidean distance in total variation. This bounds the output error from gate approximation
before discarding workspace and unused wires. -/
theorem finiteTvDist_born_le {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    finiteTvDist (fun i => ‖ψ i‖ ^ 2) (fun i => ‖φ i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  let d (i : ι) : ℝ := ‖ψ i - φ i‖
  let m (i : ι) : ℝ := ‖ψ i‖ + ‖φ i‖
  have hPoint (i : ι) : |‖ψ i‖ ^ 2 - ‖φ i‖ ^ 2| ≤ d i * m i := by
    rw [show ‖ψ i‖ ^ 2 - ‖φ i‖ ^ 2 = (‖ψ i‖ - ‖φ i‖) * m i by dsimp [m]; ring,
      abs_mul, abs_of_nonneg (by dsimp [m]; positivity : 0 ≤ m i)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (ψ i) (φ i))
      (by dsimp [m]; positivity)
  have hM : ∑ i, m i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * ‖ψ i‖ ^ 2 + 2 * ‖φ i‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [m]
        nlinarith [sq_nonneg (‖ψ i‖ - ‖φ i‖)]
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ, hφ]; norm_num
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i, d i * m i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPoint i) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ i, d i ^ 2) * Real.sqrt (∑ i, m i ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ d m) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ i, d i ^ 2) * 2) := by
      gcongr
      rw [← show Real.sqrt 4 = 2 by norm_num]
      exact Real.sqrt_le_sqrt hM
    _ = _ := by dsimp [d]; ring

/-- Postprocessing a basis measurement by reading selected output bits preserves the same
Born error bound. The readout may also encode or discard information. -/
theorem tvDist_born_readout_le {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (read : ι → Option Str) :
    tvDist (fun z => ∑ i, if read i = z then ‖ψ i‖ ^ 2 else 0)
      (fun z => ∑ i, if read i = z then ‖φ i‖ ^ 2 else 0) ≤
      Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  exact (tvDist_read_history_le read _ _).trans (finiteTvDist_born_le ψ φ hψ hφ)

/-- Approximating each gate by a contraction changes the final vector by at most the sum of
its gate errors in operator norm, plus any initial vector error. -/
theorem norm_gateSequence_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gates : List ((E →L[ℝ] E) × (E →L[ℝ] E))) (ψ φ : E)
    (hφ : ‖φ‖ ≤ 1) (hA : ∀ p ∈ gates, ‖p.1‖ ≤ 1) (hB : ∀ p ∈ gates, ‖p.2‖ ≤ 1) :
    ‖gates.foldl (fun ψ p => p.1 ψ) ψ - gates.foldl (fun φ p => p.2 φ) φ‖ ≤
      ‖ψ - φ‖ + (gates.map fun p => ‖p.1 - p.2‖).sum := by
  induction gates generalizing ψ φ with
  | nil => simp
  | cons p tail ih =>
    have hpA := hA p List.mem_cons_self
    have hpB := hB p List.mem_cons_self
    have hφ' : ‖p.2 φ‖ ≤ 1 := by
      calc
        _ ≤ ‖p.2‖ * ‖φ‖ := p.2.le_opNorm φ
        _ ≤ 1 * 1 := by gcongr
        _ = _ := one_mul 1
    have hTail := ih (p.1 ψ) (p.2 φ) hφ'
      (fun q hq => hA q (List.mem_cons_of_mem p hq))
      (fun q hq => hB q (List.mem_cons_of_mem p hq))
    have hOp : ‖p.1 (ψ - φ)‖ ≤ ‖ψ - φ‖ :=
      (p.1.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hpA)
    have hErr : ‖(p.1 - p.2) φ‖ ≤ ‖p.1 - p.2‖ :=
      ((p.1 - p.2).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hφ)
    have hStep : ‖p.1 ψ - p.2 φ‖ ≤ ‖ψ - φ‖ + ‖p.1 - p.2‖ := by
      rw [show p.1 ψ - p.2 φ = p.1 (ψ - φ) + (p.1 - p.2) φ by
        rw [map_sub, sub_apply]
        abel]
      exact (norm_add_le _ _).trans (add_le_add hOp hErr)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact hTail.trans (by linarith only [hStep])

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_LocalGateEmbedding


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Apply a rectangular local matrix, with independently laid-out input and output wires.
The spectator basis assignment is preserved. -/
def localMatrixBetweenWithSpectators {ι' α' : Type*}
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) : Matrix ι ι' ℝ :=
  (Matrix.blockDiagonal (fun _ : β => A)).submatrix output input

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] in
theorem localMatrixBetweenWithSpectators_adjoint {ι' α' : Type*}
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) :
    (localMatrixBetweenWithSpectators output input A)ᴴ =
      localMatrixBetweenWithSpectators input output Aᴴ := by
  simp only [localMatrixBetweenWithSpectators, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
theorem localMatrixBetweenWithSpectators_mul {ι' ι'' α' α'' : Type*}
    [Fintype ι'] [Fintype α'] (output : ι ≃ α × β) (middle : ι' ≃ α' × β) (input : ι'' ≃ α'' × β)
    (A : Matrix α α' ℝ) (B : Matrix α' α'' ℝ) :
    localMatrixBetweenWithSpectators output middle A * localMatrixBetweenWithSpectators middle input B =
      localMatrixBetweenWithSpectators output input (A * B) := by
  unfold localMatrixBetweenWithSpectators
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

/-- Apply the local matrix on the acted-on wires and the identity on every spectator. -/
def localMatrixWithSpectators (layout : ι ≃ α × β) (A : Matrix α α ℝ) : Matrix ι ι ℝ :=
  (Matrix.blockDiagonal (fun _ : β => A)).submatrix layout layout

omit [Fintype ι] [Fintype α] [Fintype β] in
theorem localMatrixWithSpectators_one (layout : ι ≃ α × β) :
    localMatrixWithSpectators layout 1 = 1 := by
  change (Matrix.blockDiagonal (1 : β → Matrix α α ℝ)).submatrix layout layout = 1
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

omit [DecidableEq ι] [DecidableEq α] in
/-- The same wire layout can be used to embed every gate of a local composition. -/
theorem localMatrixWithSpectators_mul (layout : ι ≃ α × β) (A B : Matrix α α ℝ) :
    localMatrixWithSpectators layout (A * B) =
      localMatrixWithSpectators layout A * localMatrixWithSpectators layout B := by
  unfold localMatrixWithSpectators
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

private noncomputable def cvqcPrivate5_localSlice (layout : ι ≃ α × β)
    (v : EuclideanSpace ℝ ι) (b : β) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun a => v.ofLp (layout.symm (a, b)))

omit [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
private theorem cvqcPrivate5_norm_sq_eq_sum_localSlices (layout : ι ≃ α × β)
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ∑ b, ‖cvqcPrivate5_localSlice layout v b‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (v.ofLp x) ^ 2) = ∑ b, ∑ a, (v.ofLp (layout.symm (a, b))) ^ 2
  rw [Fintype.sum_equiv layout _ (fun p => (v.ofLp (layout.symm p)) ^ 2) (by simp),
    Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
/-- In each spectator slice, the rectangular extension acts by the original local matrix. -/
theorem localMatrixBetweenWithSpectators_mulVec {ι' α' : Type*} [Fintype ι'] [Fintype α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) (v : ι' → ℝ)
    (x : ι) :
    (localMatrixBetweenWithSpectators output input A *ᵥ v) x =
      (A *ᵥ fun a => v (input.symm (a, (output x).2))) (output x).1 := by
  change (∑ y, Matrix.blockDiagonal (fun _ : β => A) (output x) (input y) * v y) =
    ∑ a, A (output x).1 a * v (input.symm (a, (output x).2))
  rw [Fintype.sum_equiv input _
    (fun p => Matrix.blockDiagonal (fun _ : β => A) (output x) p * v (input.symm p))
    (by intro y; simp), Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit [DecidableEq ι] [DecidableEq α] in
/-- In each spectator slice, the ambient operator acts by the original local operator. -/
theorem localMatrixWithSpectators_mulVec (layout : ι ≃ α × β) (A : Matrix α α ℝ) (v : ι → ℝ)
    (x : ι) :
    (localMatrixWithSpectators layout A *ᵥ v) x =
      (A *ᵥ fun a => v (layout.symm (a, (layout x).2))) (layout x).1 :=
  localMatrixBetweenWithSpectators_mulVec layout layout A v x

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
private theorem cvqcPrivate5_localSlice_localMatrixBetweenWithSpectators {ι' α' : Type*}
    [Fintype ι'] [Fintype α'] [DecidableEq ι'] [DecidableEq α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β)
    (A : Matrix α α' ℝ) (v : EuclideanSpace ℝ ι') (b : β) :
    cvqcPrivate5_localSlice output (Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input A) v) b =
      Matrix.toEuclideanLin A (cvqcPrivate5_localSlice input v b) := by
  apply WithLp.ofLp_injective 2
  funext a
  change (localMatrixBetweenWithSpectators output input A *ᵥ v.ofLp) (output.symm (a, b)) = _
  rw [localMatrixBetweenWithSpectators_mulVec, Equiv.apply_symm_apply]
  rfl

private theorem cvqcPrivate5_localSlice_localMatrixWithSpectators (layout : ι ≃ α × β)
    (A : Matrix α α ℝ) (v : EuclideanSpace ℝ ι) (b : β) :
    cvqcPrivate5_localSlice layout (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) v) b =
      Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A (cvqcPrivate5_localSlice layout v b) := by
  apply WithLp.ofLp_injective 2
  funext a
  change (localMatrixWithSpectators layout A *ᵥ v.ofLp) (layout.symm (a, b)) = _
  rw [localMatrixWithSpectators_mulVec, Equiv.apply_symm_apply]
  rfl

/-- Extending a real operator by identity on spectator wires preserves its isometry property. -/
theorem norm_apply_localMatrixWithSpectators (layout : ι ≃ α × β) (A : Matrix α α ℝ)
    (hA : ∀ v, ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A v‖ = ‖v‖)
    (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cvqcPrivate5_norm_sq_eq_sum_localSlices layout, cvqcPrivate5_norm_sq_eq_sum_localSlices layout]
  simp only [cvqcPrivate5_localSlice_localMatrixWithSpectators, hA]

/-- An operator's Euclidean norm bound holds on a larger register with spectator wires. -/
theorem opNorm_localMatrixWithSpectators_le (layout : ι ≃ α × β) (A : Matrix α α ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A)‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A‖ := by
  let B := Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg v))).mp
  rw [cvqcPrivate5_norm_sq_eq_sum_localSlices layout, mul_pow, cvqcPrivate5_norm_sq_eq_sum_localSlices layout v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [cvqcPrivate5_localSlice_localMatrixWithSpectators, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (cvqcPrivate5_localSlice layout v b)) 2

/-- Local synthesis error does not increase when both matrices are embedded on the same wires
of the enlarged register. -/
theorem opNorm_sub_localMatrixWithSpectators_le (layout : ι ≃ α × β) (A B : Matrix α α ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A -
        Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) B‖ := by
  have hSub : localMatrixWithSpectators layout (A - B) =
      localMatrixWithSpectators layout A - localMatrixWithSpectators layout B := by
    ext x y
    simp only [localMatrixWithSpectators, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply]
    split <;> simp_all
  simpa only [hSub, map_sub] using opNorm_localMatrixWithSpectators_le layout (A - B)

/-- Extending an initialized approximation by the identity on spectator wires preserves
its error bound. The input can be entangled across the local and spectator registers. -/
theorem norm_initialized_sub_withSpectators_le {ι' α' : Type*}
    [Fintype ι'] [Fintype α'] [DecidableEq ι'] [DecidableEq α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β)
    (U : Matrix α α ℝ) (J : Matrix α α' ℝ) (A : Matrix α' α' ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ α',
      ‖Matrix.toEuclideanLin U (Matrix.toEuclideanLin J x) -
        Matrix.toEuclideanLin J (Matrix.toEuclideanLin A x)‖ ≤ ε * ‖x‖)
    (x : EuclideanSpace ℝ ι') :
    ‖Matrix.toEuclideanLin (localMatrixWithSpectators output U)
        (Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J) x) -
      Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J)
        (Matrix.toEuclideanLin (localMatrixWithSpectators input A) x)‖ ≤ ε * ‖x‖ := by
  let u := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output output U)
  let j := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J)
  let a := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators input input A)
  change ‖u (j x) - j (a x)‖ ≤ ε * ‖x‖
  have hSlice (v w : EuclideanSpace ℝ ι) (b : β) :
      cvqcPrivate5_localSlice output (v - w) b = cvqcPrivate5_localSlice output v b - cvqcPrivate5_localSlice output w b := rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).mp
  rw [cvqcPrivate5_norm_sq_eq_sum_localSlices output, mul_pow, cvqcPrivate5_norm_sq_eq_sum_localSlices input x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simp only [hSlice, u, j, a, cvqcPrivate5_localSlice_localMatrixBetweenWithSpectators, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hError (cvqcPrivate5_localSlice input x b)) 2

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_Realification


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The phase wire stores the real part in its zero slice and the imaginary part in its one slice. -/
def realifyState {α : Type*} (ψ : α → ℂ) (x : α × Bool) : ℝ :=
  if x.2 then (ψ x.1).im else (ψ x.1).re

/-- Real block matrix `[[Re U, -Im U], [Im U, Re U]]`, with the added bit as the block index. -/
def realifyMatrix {α β : Type*} (U : Matrix α β ℂ) : Matrix (α × Bool) (β × Bool) ℝ :=
  Matrix.of fun x y =>
    if x.2 then (if y.2 then (U x.1 y.1).re else (U x.1 y.1).im)
    else (if y.2 then -(U x.1 y.1).im else (U x.1 y.1).re)

/-- Realification adds the phase wire to an acted-on register and leaves every spectator
wire untouched. -/
theorem realifyMatrix_spectator {α β γ : Type*} [DecidableEq γ] (U : Matrix α β ℂ)
    (i : α) (j : β) (g h : γ) (a b : Bool) :
    realifyMatrix (Matrix.of fun (x : α × γ) (y : β × γ) =>
      if x.2 = y.2 then U x.1 y.1 else 0) ((i, g), a) ((j, h), b) =
      if g = h then realifyMatrix U (i, a) (j, b) else 0 := by
  by_cases he : g = h <;> cases a <;> cases b <;> simp [realifyMatrix, he]

/-- The real block matrix performs the original complex gate on the realified state. -/
theorem realifyMatrix_mulVec {α β : Type*} [Fintype β]
    (U : Matrix α β ℂ) (ψ : β → ℂ) :
    realifyMatrix U *ᵥ realifyState ψ = realifyState (U *ᵥ ψ) := by
  funext x
  obtain ⟨i, b⟩ := x
  cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      realifyMatrix, realifyState, Matrix.of_apply, Bool.false_eq_true, if_false, if_true,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  all_goals
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem realifyMatrix_mul {α β γ : Type*} [Fintype β]
    (U : Matrix α β ℂ) (V : Matrix β γ ℂ) :
    realifyMatrix (U * V) = realifyMatrix U * realifyMatrix V := by
  ext x z
  obtain ⟨i, a⟩ := x
  obtain ⟨k, b⟩ := z
  cases a <;> cases b <;>
    simp only [realifyMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;>
    intro j _ <;> ring

theorem realifyMatrix_conjTranspose {α β : Type*} (U : Matrix α β ℂ) :
    realifyMatrix Uᴴ = (realifyMatrix U)ᵀ := by
  ext x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  cases a <;> cases b <;>
    simp [realifyMatrix, Matrix.conjTranspose_apply]

theorem realifyMatrix_one {α : Type*} [DecidableEq α] :
    realifyMatrix (1 : Matrix α α ℂ) = 1 := by
  ext x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  by_cases h : i = j
  · subst j
    cases a <;> cases b <;> simp [realifyMatrix, Matrix.one_apply]
  · cases a <;> cases b <;> simp [realifyMatrix, Matrix.one_apply, h]

/-- Unitary gates realify to orthogonal gates on the register with its phase wire. -/
theorem realifyMatrix_orthogonal {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) :
    (realifyMatrix U)ᵀ * realifyMatrix U = 1 := by
  rw [← realifyMatrix_conjTranspose, ← realifyMatrix_mul, hU, realifyMatrix_one]

private def cvqcPrivate6_phaseBlockEquiv (α : Type*) : α ⊕ α ≃ α × Bool where
  toFun
    | .inl i => (i, false)
    | .inr i => (i, true)
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl

/-- The real block determinant is the squared modulus of the complex determinant. -/
theorem realifyMatrix_det {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) :
    (realifyMatrix U).det = Complex.normSq U.det := by
  let A := U.map fun z => ((z.re : ℝ) : ℂ)
  let B := U.map fun z => ((z.im : ℝ) : ℂ)
  let iI : Matrix α α ℂ := Complex.I • (1 : Matrix α α ℂ)
  let changeBasis := Matrix.fromBlocks (1 : Matrix α α ℂ) iI 1 (-iI)
  let realBlock := Matrix.fromBlocks A (-B) B A
  let complexBlock := Matrix.fromBlocks U 0 0 (U.map (starRingEnd ℂ))
  have hBlock : realBlock = ((realifyMatrix U).map Complex.ofRealHom).submatrix
      (cvqcPrivate6_phaseBlockEquiv α) (cvqcPrivate6_phaseBlockEquiv α) := by
    ext (i | i) (j | j) <;>
      simp [realBlock, A, B, cvqcPrivate6_phaseBlockEquiv, realifyMatrix, Matrix.submatrix_apply]
  have hIntertwine : changeBasis * realBlock = complexBlock * changeBasis := by
    simp only [changeBasis, realBlock, complexBlock, Matrix.fromBlocks_multiply, iI,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero]
    apply Matrix.fromBlocks_inj.mpr
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      ext i j <;>
      apply Complex.ext <;>
      simp [A, B, Matrix.map_apply, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have hNonzero : changeBasis.det ≠ 0 := by
    simp only [changeBasis, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, iI]
    have hScale : -(Complex.I • (1 : Matrix α α ℂ)) - Complex.I • (1 : Matrix α α ℂ) =
        (-(2 : ℂ) * Complex.I) • (1 : Matrix α α ℂ) := by
      module
    rw [hScale, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hDet := congrArg Matrix.det hIntertwine
  simp only [Matrix.det_mul] at hDet
  have hDiag : complexBlock.det = U.det * star U.det := by
    simp [complexBlock, Matrix.det_fromBlocks_zero₂₁, RingHom.map_det]
  have hSame : realBlock.det = complexBlock.det :=
    mul_left_cancel₀ hNonzero (hDet.trans (mul_comm _ _))
  rw [hBlock, Matrix.det_submatrix_equiv_self, hDiag] at hSame
  change (Complex.ofRealHom.mapMatrix (realifyMatrix U)).det = U.det * star U.det at hSame
  rw [← RingHom.map_det] at hSame
  exact Complex.ofReal_injective (hSame.trans (Complex.mul_conj _))

/-- The realification of a unitary has determinant one, so local realified target gates
lie in the special orthogonal group. -/
theorem realifyMatrix_det_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) :
    (realifyMatrix U).det = 1 := by
  have h := congrArg Matrix.det hU
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  change (starRingEnd ℂ) U.det * U.det = 1 at h
  rw [mul_comm, Complex.mul_conj] at h
  rw [realifyMatrix_det]
  exact_mod_cast h

/-- The total Born weight at a data basis configuration, summing over the phase wire. -/
theorem realifyState_marginal {α : Type*} (ψ : α → ℂ) (x : α) :
    ∑ b, (realifyState ψ (x, b)) ^ 2 = ‖ψ x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [realifyState, pow_two, add_comm]

private def cvqcPrivate6_oneWireMatrix {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => if y = Function.update x i (y i) then U (x i) (y i) else 0

private theorem cvqcPrivate6_oneWireMatrix_mulVec {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    cvqcPrivate6_oneWireMatrix U i *ᵥ ψ = apply1 U i ψ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, cvqcPrivate6_oneWireMatrix, Matrix.of_apply, apply1, ite_mul, zero_mul]
  calc
    _ = ∑ y : Qubits n, ∑ b : Bool,
        if y = Function.update x i b then U (x i) b * ψ y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (y i)]
      · intro b _ hb
        apply if_neg
        intro h
        apply hb
        simpa using (congrFun h i).symm
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp

/-- Matrix semantics of an instruction in the repository's Clifford+T target language. -/
noncomputable def instrMatrix {n : ℕ} (g : Instr n) : Matrix (Qubits n) (Qubits n) ℂ :=
  match g with
  | .h i => cvqcPrivate6_oneWireMatrix hMat i
  | .s i => cvqcPrivate6_oneWireMatrix sMat i
  | .t i => cvqcPrivate6_oneWireMatrix tMat i
  | .x i => cvqcPrivate6_oneWireMatrix xMat i
  | .cnot i j _ => Matrix.of fun x y =>
      if y = Function.update x j (xor (x j) (x i)) then 1 else 0

theorem instrMatrix_mulVec {n : ℕ} (g : Instr n) (ψ : QState n) :
    instrMatrix g *ᵥ ψ = g.apply ψ := by
  cases g with
  | h i => exact cvqcPrivate6_oneWireMatrix_mulVec hMat i ψ
  | s i => exact cvqcPrivate6_oneWireMatrix_mulVec sMat i ψ
  | t i => exact cvqcPrivate6_oneWireMatrix_mulVec tMat i ψ
  | x i => exact cvqcPrivate6_oneWireMatrix_mulVec xMat i ψ
  | cnot i j h =>
    funext x
    simp only [instrMatrix, Instr.apply, cnotState, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private noncomputable def cvqcPrivate6_runRealifiedLayer {n : ℕ} (l : List (Instr n))
    (ψ : Qubits n × Bool → ℝ) : Qubits n × Bool → ℝ :=
  l.foldl (fun v g => realifyMatrix (instrMatrix g) *ᵥ v) ψ

/-- Evaluate the real block matrices of the target instructions with one shared phase wire. -/
noncomputable def runRealified {n : ℕ} (c : Layered n) (ψ : Qubits n × Bool → ℝ) :
    Qubits n × Bool → ℝ :=
  c.foldl (fun v l => cvqcPrivate6_runRealifiedLayer l v) ψ

private theorem cvqcPrivate6_runRealifiedLayer_eq {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    cvqcPrivate6_runRealifiedLayer l (realifyState ψ) = realifyState (runLayer l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    change cvqcPrivate6_runRealifiedLayer l (realifyMatrix (instrMatrix g) *ᵥ realifyState ψ) =
      realifyState (runLayer l (g.apply ψ))
    rw [realifyMatrix_mulVec, instrMatrix_mulVec, ih]

/-- The whole realified target gives exactly the real and imaginary slices of the original. -/
theorem runRealified_eq {n : ℕ} (c : Layered n) (ψ : QState n) :
    runRealified c (realifyState ψ) = realifyState (runLayered c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change runRealified c (cvqcPrivate6_runRealifiedLayer l (realifyState ψ)) =
      realifyState (runLayered c (runLayer l ψ))
    rw [cvqcPrivate6_runRealifiedLayer_eq, ih]

/-- All data and phase bits start at zero when realifying the target's initial state. -/
theorem realifyState_zeroState (n : ℕ) :
    realifyState (zeroState n) =
      fun x => if x.1 = (fun _ => false) ∧ x.2 = false then 1 else 0 := by
  funext x
  obtain ⟨w, b⟩ := x
  cases b <;> simp [realifyState, zeroState, apply_ite]

/-- Realification preserves every target output probability after the phase wire is discarded. -/
theorem TargetCircuit.realified_outputDist (C : TargetCircuit) (y : Qubits C.outW.length) :
    (∑ x : Qubits C.n × Bool, if (∀ j : Fin C.outW.length, x.1 (C.outW.get j) = y j) then
      (runRealified C.circ (realifyState (zeroState C.n)) x) ^ 2 else 0) = C.outputDist y := by
  rw [runRealified_eq, Fintype.sum_prod_type]
  unfold TargetCircuit.outputDist
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ j : Fin C.outW.length, x (C.outW.get j) = y j
  · simp only [if_pos h, realifyState_marginal]
  · simp only [if_neg h, Finset.sum_const_zero]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PadDowngrade


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The public correction in the cut-and-choose protocol of Section 6. -/
def downgradeCommand (x : ZMod 2) (t : ZMod 8) : ZMod 4 :=
  if x = 0 then -(t.val : ZMod 4) else (t.val : ZMod 4)

/-- The retained Pauli `Z` key after applying the public correction. -/
def downgradePhase (x : ZMod 2) (t : ZMod 8) : ZMod 2 :=
  let τ := (downgradeCommand x t).val
  let exponent : ℤ := (t.val : ℤ) + (if x = 0 then (τ : ℤ) else -(τ : ℤ))
  ((exponent / 4 : ℤ) : ZMod 2)

private def cvqcPrivate7_recoverPadExponent (x z : ZMod 2) (τ : ZMod 4) : ZMod 8 :=
  (if x = 0 then -(τ.val : ZMod 8) else (τ.val : ZMod 8)) + 4 * (z.val : ZMod 8)

/-- For uniform keys, the Pauli keys and the public command are independent uniform coordinates.
The equivalence encodes the change of variables and its specified inverse. -/
def downgradeKeyEquiv : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 2 × ZMod 4) where
  toFun p := (p.1, downgradePhase p.1 p.2, downgradeCommand p.1 p.2)
  invFun p := (p.1, cvqcPrivate7_recoverPadExponent p.1 p.2.1 p.2.2)
  left_inv := by decide
  right_inv := by decide

private lemma cvqcPrivate7_exponent_zero (t : ZMod 8) :
    ((downgradeCommand 0 t).val + t.val) % 8 = 4 * (downgradePhase 0 t).val := by decide +revert

private lemma cvqcPrivate7_exponent_one (t : ZMod 8) :
    t.val = ((downgradeCommand 1 t).val + 4 * (downgradePhase 1 t).val) % 8 := by decide +revert

noncomputable def eighthRoot : ℂ := Complex.exp (Complex.I * Real.pi / 4)

theorem eighthRoot_sq : eighthRoot ^ 2 = Complex.I := by
  rw [eighthRoot, ← Complex.exp_nat_mul]
  change Complex.exp ((2 : ℂ) * (Complex.I * Real.pi / 4)) = Complex.I
  rw [show (2 : ℂ) * (Complex.I * Real.pi / 4) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

lemma eighthRoot_four : eighthRoot ^ 4 = -1 := by
  rw [eighthRoot, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  ring

private lemma cvqcPrivate7_eighthRoot_eight : eighthRoot ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
  norm_num

lemma eighthRoot_norm : ‖eighthRoot‖ = 1 := by
  simp [eighthRoot, Complex.norm_exp, Complex.mul_re]

theorem eighthRoot_pow_add (a b : ZMod 8) : eighthRoot ^ (a + b).val = eighthRoot ^ a.val * eighthRoot ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) cvqcPrivate7_eighthRoot_eight, pow_add]

theorem gateT_pow_four_eq_pauliZ : gateT ^ 4 = pauliZ := by
  have h := eighthRoot_four
  dsimp [eighthRoot] at h
  ext i j
  cases i <;> cases j <;> simp [gateT, pauliZ, Matrix.diagonal_pow, h]

private theorem cvqcPrivate7_gateT_pow_eight_eq_one : gateT ^ 8 = 1 := by
  have h := cvqcPrivate7_eighthRoot_eight
  dsimp [eighthRoot] at h
  ext i j
  cases i <;> cases j <;> simp [gateT, Matrix.diagonal_pow, h]

/-- The `T` gate respects addition of its exponents modulo eight. -/
theorem gateT_pow_add (a b : ZMod 8) : gateT ^ (a + b).val = gateT ^ a.val * gateT ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) cvqcPrivate7_gateT_pow_eight_eq_one, pow_add]

/-- Moving `X` through the phase power negates its exponent with the displayed scalar. -/
theorem gateT_mul_pauliX_phase (a b : ZMod 8) :
    gateT ^ a.val * pauliX * gateT ^ b.val =
      eighthRoot ^ a.val • (pauliX * gateT ^ (b - a).val) := by
  have hPhase : eighthRoot ^ b.val = eighthRoot ^ a.val * eighthRoot ^ (b - a).val := by
    rw [← pow_add, pow_eq_pow_mod (a.val + (b - a).val) cvqcPrivate7_eighthRoot_eight,
      ← ZMod.val_add, show a + (b - a) = b by ring]
  dsimp [eighthRoot] at hPhase ⊢
  ext i j
  cases i <;> cases j <;>
    simp [gateT, pauliX, Matrix.diagonal_pow, Matrix.mul_apply, hPhase]

/-- The same commutation identity with its scalar retained only up to unit norm. -/
theorem gateT_mul_pauliX (a b : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ gateT ^ a.val * pauliX * gateT ^ b.val =
      ω • (pauliX * gateT ^ (b - a).val) :=
  ⟨eighthRoot ^ a.val, by simp [norm_pow, eighthRoot_norm], gateT_mul_pauliX_phase a b⟩

/-- Given the equatorial preparation label and a fresh `X` key, compute the initial `T` key
used by the verifier in Protocol 14.1. -/
def equatorPadExponent (x : ZMod 2) (u : ZMod 8) : ZMod 8 := if x = 0 then u else -u

/-- The uniform equatorial label and fresh `X` key give a uniform pair of pad keys. -/
def equatorPadKeyEquiv : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 8) where
  toFun p := (p.1, equatorPadExponent p.1 p.2)
  invFun p := (p.1, equatorPadExponent p.1 p.2)
  left_inv := by
    rintro ⟨x, u⟩
    by_cases h : x = 0 <;> simp [equatorPadExponent, h]
  right_inv := by
    rintro ⟨x, u⟩
    by_cases h : x = 0 <;> simp [equatorPadExponent, h]

/-- The two computational-basis amplitudes of the equatorial state with label `u`. -/
noncomputable def equatorialState (u : ZMod 8) : Bool → ℂ :=
  fun b => ((Real.sqrt 2 : ℂ)⁻¹) * if b then eighthRoot ^ u.val else 1

private lemma cvqcPrivate7_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The prepared equatorial state is a padded `|+⟩` with the verifier's chosen keys. -/
theorem padXT_apply_equator (x : ZMod 2) (u : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      padXT x (equatorPadExponent x u) *ᵥ equatorialState 0 = ω • equatorialState u := by
  rcases cvqcPrivate7_zero_or_one x with rfl | rfl
  · refine ⟨1, norm_one, ?_⟩
    funext b
    cases b <;>
      simp [padXT, equatorPadExponent, gateT, eighthRoot, equatorialState, Matrix.diagonal_pow,
        Matrix.mulVec, dotProduct, mul_comm]
  · have hProd : eighthRoot ^ (-u).val * eighthRoot ^ u.val = 1 := by
      rw [← pow_add, pow_eq_pow_mod ((-u).val + u.val) cvqcPrivate7_eighthRoot_eight, ← ZMod.val_add, neg_add_cancel]
      rfl
    refine ⟨eighthRoot ^ (-u).val, by simp [norm_pow, eighthRoot_norm], ?_⟩
    dsimp [eighthRoot] at hProd ⊢
    funext b
    cases b <;>
      simp [padXT, equatorPadExponent, gateT, eighthRoot, equatorialState, pauliX, ZMod.val_one,
        Matrix.diagonal_pow, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← mul_assoc, mul_comm _ ((Real.sqrt 2 : ℂ)⁻¹), mul_assoc, hProd, mul_one]

/-- A computational-basis preparation uses the label as the `X` key. Any `T` key
represents the same prepared basis state. -/
theorem padXT_apply_basis_zero (x : ZMod 2) (t : ZMod 8) :
    padXT x t *ᵥ (Pi.single false (1 : ℂ)) = Pi.single (decide (x = 1)) (1 : ℂ) := by
  rcases cvqcPrivate7_zero_or_one x with rfl | rfl <;> funext b <;> cases b <;>
    simp [padXT, gateT, pauliX, ZMod.val_one, Matrix.diagonal_pow, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The Section 6 correction sends `X^x T^t` to the retained Pauli pad, up to a scalar of
unit norm. -/
theorem padDowngrade (x : ZMod 2) (t : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      gateT ^ (downgradeCommand x t).val * padXT x t =
        ω • (pauliX ^ x.val * pauliZ ^ (downgradePhase x t).val) := by
  rcases cvqcPrivate7_zero_or_one x with rfl | rfl
  · let τ := (downgradeCommand 0 t).val
    let z := (downgradePhase 0 t).val
    have hPhase : eighthRoot ^ τ * eighthRoot ^ t.val = (-1 : ℂ) ^ z := by
      rw [← pow_add, pow_eq_pow_mod (τ + t.val) cvqcPrivate7_eighthRoot_eight]
      rw [cvqcPrivate7_exponent_zero, pow_mul, eighthRoot_four]
    refine ⟨1, norm_one, ?_⟩
    change gateT ^ τ * padXT 0 t = (1 : ℂ) • (pauliX ^ (0 : ZMod 2).val * pauliZ ^ z)
    dsimp [eighthRoot] at hPhase
    ext i j
    cases i <;> cases j <;>
      simp [padXT, gateT, pauliZ, Matrix.diagonal_pow, Matrix.mul_apply, hPhase]
  · let τ := (downgradeCommand 1 t).val
    let z := (downgradePhase 1 t).val
    have hPhase : eighthRoot ^ t.val = eighthRoot ^ τ * (-1 : ℂ) ^ z := by
      have h : t.val = (τ + 4 * z) % 8 := cvqcPrivate7_exponent_one t
      rw [h, ← pow_eq_pow_mod (τ + 4 * z) cvqcPrivate7_eighthRoot_eight, pow_add, pow_mul, eighthRoot_four]
    refine ⟨eighthRoot ^ τ, by simp [norm_pow, eighthRoot_norm], ?_⟩
    change gateT ^ τ * padXT 1 t = eighthRoot ^ τ • (pauliX ^ (1 : ZMod 2).val * pauliZ ^ z)
    dsimp [eighthRoot] at hPhase ⊢
    ext i j
    cases i <;> cases j <;>
      simp [padXT, gateT, pauliX, pauliZ, ZMod.val_one, Matrix.diagonal_pow, Matrix.mul_apply,
        hPhase]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProverNormalization


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Only the first `rounds` steps can affect an interaction of that length. -/
def Prover.takeSteps (P : Prover) (rounds : ℕ) : Prover := ⟨P.n, P.steps.take rounds⟩

private theorem cvqcPrivate8_runFrom_takeSteps (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) (h : i + k ≤ R) :
    runFrom A (P.takeSteps R) z i k tr ψ = runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom]
    rw [show (P.takeSteps R).steps[i]? = P.steps[i]? from
      List.getElem?_take_of_lt (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    cases hStep : P.steps[i]? with
    | none => exact ih _ _ _ (by omega)
    | some s =>
      apply Finset.sum_congr rfl
      intro a _
      exact ih _ _ _ (by omega)

/-- Discarding prover steps after the verifier stops preserves the entire output law. -/
theorem runParty_takeSteps (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str) :
    runParty A (P.takeSteps R) R z = runParty A P R z :=
  cvqcPrivate8_runFrom_takeSteps A P R z 0 R [] _ (by omega)

/-- The description of a truncated prover can have at most this many rounds, even when
empty rounds contribute no size in the published prover metric. -/
theorem Prover.takeSteps_length_le (P : Prover) (R : ℕ) : (P.takeSteps R).steps.length ≤ R := by
  simp [takeSteps]

theorem Prover.takeSteps_size_le (P : Prover) (R : ℕ) : (P.takeSteps R).size ≤ P.size := by
  let cost := fun s : RoundStep P.n => s.inW.length + numInstr s.circ + s.outW.length
  change P.n + ((P.steps.take R).map cost).sum ≤ P.n + (P.steps.map cost).sum
  have hSplit := congrArg (fun ls : List (RoundStep P.n) => (ls.map cost).sum)
    (List.take_append_drop R P.steps)
  rw [List.map_append, List.sum_append] at hSplit
  omega

/-- Serialize a circuit's gate order into layers with exactly one instruction apiece. -/
def singletonLayers {n : ℕ} (c : Layered n) : Layered n := c.flatten.map fun g => [g]

theorem runLayered_eq_runLayer_flatten {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered c ψ = runLayer c.flatten ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    simp only [runLayered, List.foldl_cons, List.flatten_cons, runLayer, List.foldl_append]
    exact ih _

private theorem cvqcPrivate8_flatten_singletonLayers {n : ℕ} (c : Layered n) :
    (singletonLayers c).flatten = c.flatten := by
  unfold singletonLayers
  induction c.flatten with
  | nil => rfl
  | cons g gs ih => simp [ih]

theorem singletonLayers_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (singletonLayers c) ψ = runLayered c ψ := by
  simp only [runLayered_eq_runLayer_flatten, cvqcPrivate8_flatten_singletonLayers]

theorem singletonLayers_layerOk {n : ℕ} (c : Layered n) :
    ∀ l ∈ singletonLayers c, LayerOk l := by
  intro l hl
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
  simp [LayerOk]

theorem singletonLayers_numInstr {n : ℕ} (c : Layered n) :
    numInstr (singletonLayers c) = numInstr c := by
  simp only [numInstr, ← List.length_flatten, cvqcPrivate8_flatten_singletonLayers]

/-- Remove parallel grouping from an adversarial distinguisher without changing inputs. -/
def QDistinguisher.serialize (D : QDistinguisher) : QDistinguisher :=
  { D with circ := singletonLayers D.circ }

theorem QDistinguisher.serialize_accept (D : QDistinguisher) (z : Option Str) :
    D.serialize.accept z = D.accept z := by
  simp only [QDistinguisher.serialize, QDistinguisher.accept, singletonLayers_run]
  rfl

theorem QDistinguisher.serialize_size (D : QDistinguisher) :
    D.serialize.size = D.size := by
  simp only [QDistinguisher.serialize, QDistinguisher.size, singletonLayers_numInstr]

theorem QDistinguisher.serialize_valid (D : QDistinguisher) (h : D.inW.Nodup) :
    D.serialize.Valid := ⟨h, singletonLayers_layerOk D.circ⟩

private def RoundStep.cvqcPrivate8_serialize {n : ℕ} (s : RoundStep n) : RoundStep n :=
  { s with circ := singletonLayers s.circ }

/-- Group each gate of each round into a separate circuit layer. -/
def Prover.serialize (P : Prover) : Prover := ⟨P.n, P.steps.map RoundStep.cvqcPrivate8_serialize⟩

private theorem cvqcPrivate8_runFrom_serialize (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    runFrom A P.serialize z i k tr ψ = runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom]
    rw [show P.serialize.steps[i]? = P.steps[i]?.map RoundStep.cvqcPrivate8_serialize from List.getElem?_map]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    cases hStep : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      simp only [Option.map_some, RoundStep.cvqcPrivate8_serialize]
      apply Finset.sum_congr rfl
      intro a _
      let tr' := tr ++ [(A.msg tr r, List.ofFn a)]
      let ψ' := loadX s.inW (padEnc (A.msg tr r)) ψ
      have hLayer := congrArg (fun φ : QState P.n =>
        runFrom A P.serialize z (i + 1) k tr' (project s.outW a φ))
        (singletonLayers_run s.circ ψ')
      exact hLayer.trans (ih _ _ _)

theorem runParty_serialize (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str) :
    runParty A P.serialize R z = runParty A P R z := cvqcPrivate8_runFrom_serialize A P z 0 R [] _

theorem Prover.serialize_size (P : Prover) : P.serialize.size = P.size := by
  simp only [serialize, size, List.map_map, Function.comp_def, RoundStep.cvqcPrivate8_serialize, singletonLayers_numInstr]

theorem Prover.serialize_valid (P : Prover) (h : ∀ s ∈ P.steps, s.inW.Nodup ∧ s.outW.Nodup) :
    P.serialize.Valid := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  exact ⟨(h u hu).1, (h u hu).2, singletonLayers_layerOk u.circ⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DyadicTickets


set_option autoImplicit false

namespace QSampVerif.DyadicTickets

/-- The common sine and cosine of the real rotation used to implement the phase gate. -/
noncomputable def inverseSqrtTwo : ℝ := (Real.sqrt 2)⁻¹

theorem inverseSqrtTwo_pos : 0 < inverseSqrtTwo := by
  unfold inverseSqrtTwo
  positivity

theorem inverseSqrtTwo_sq : inverseSqrtTwo ^ 2 = 1 / 2 := by
  rw [inverseSqrtTwo, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem inverseSqrtTwo_lt_one : inverseSqrtTwo < 1 := by
  apply (sq_lt_sq₀ inverseSqrtTwo_pos.le zero_le_one).mp
  rw [inverseSqrtTwo_sq]
  norm_num

/-- Coefficients of the four active signed real operators in the half-scale rotation. -/
noncomputable def coefficients : Fin 4 → ℝ :=
  ![(1 + inverseSqrtTwo) / 4, (1 - inverseSqrtTwo) / 4,
    inverseSqrtTwo / 4, inverseSqrtTwo / 4]

theorem coefficients_nonneg (i : Fin 4) : 0 ≤ coefficients i := by
  fin_cases i <;> simp [coefficients] <;>
    linarith only [inverseSqrtTwo_pos, inverseSqrtTwo_lt_one]

/-- Integer rounding of `n / √2` using integer division and square root. -/
def inverseSqrtTwoFloor (n : ℕ) : ℕ := Nat.sqrt (n ^ 2 / 2)

theorem inverseSqrtTwoFloor_bounds (n : ℕ) :
    (inverseSqrtTwoFloor n : ℝ) ≤ (n : ℝ) * inverseSqrtTwo ∧
      (n : ℝ) * inverseSqrtTwo < (inverseSqrtTwoFloor n : ℝ) + 1 := by
  let k := inverseSqrtTwoFloor n
  have hLower : k ^ 2 * 2 ≤ n ^ 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mp (Nat.sqrt_le' _)
  have hUpper : n ^ 2 < (k + 1) ^ 2 * 2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_sqrt' _)
  have hLowerReal : (k : ℝ) ^ 2 * 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hLower
  have hUpperReal : (n : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 * 2 := by exact_mod_cast hUpper
  have hSquare : ((n : ℝ) * inverseSqrtTwo) ^ 2 = (n : ℝ) ^ 2 / 2 := by
    rw [mul_pow, inverseSqrtTwo_sq]
    ring
  have hNonneg : 0 ≤ (n : ℝ) * inverseSqrtTwo :=
    mul_nonneg (Nat.cast_nonneg n) inverseSqrtTwo_pos.le
  refine ⟨(sq_le_sq₀ (Nat.cast_nonneg k) hNonneg).mp ?_,
    (sq_lt_sq₀ hNonneg (by positivity : 0 ≤ (k : ℝ) + 1)).mp ?_⟩
  · rw [hSquare]
    linarith only [hLowerReal]
  · rw [hSquare]
    linarith only [hUpperReal]

theorem inverseSqrtTwoFloor_le (n : ℕ) : inverseSqrtTwoFloor n ≤ n := by
  have h := (inverseSqrtTwoFloor_bounds n).1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg n) inverseSqrtTwo_lt_one.le)
  exact_mod_cast h

private def cvqcPrivate9_eighths (bits : ℕ) : ℕ := 2 ^ bits / 8

/-- Round in pairs of tickets. The first two sizes share their rounding term with
opposite signs, keeping their sum constant. -/
def activeSizes (bits : ℕ) : Fin 4 → ℕ :=
  let a := cvqcPrivate9_eighths bits
  let k := inverseSqrtTwoFloor a
  ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k]

theorem activeSizes_even (bits : ℕ) (i : Fin 4) : Even (activeSizes bits i) := by
  fin_cases i <;> exact even_two_mul _

private theorem cvqcPrivate9_activeSizes_sum (bits : ℕ) :
    ∑ i, activeSizes bits i = 4 * (cvqcPrivate9_eighths bits + inverseSqrtTwoFloor (cvqcPrivate9_eighths bits)) := by
  rw [Fin.sum_univ_four]
  have hk := inverseSqrtTwoFloor_le (cvqcPrivate9_eighths bits)
  simp [activeSizes]
  omega

theorem activeSizes_sum_le (bits : ℕ) : ∑ i, activeSizes bits i ≤ 2 ^ bits := by
  rw [cvqcPrivate9_activeSizes_sum]
  have hk := inverseSqrtTwoFloor_le (cvqcPrivate9_eighths bits)
  have ha : cvqcPrivate9_eighths bits * 8 ≤ 2 ^ bits := Nat.div_mul_le_self _ _
  omega

/-- The unused tickets are split between the identity and its negative. -/
def fillerSize (bits : ℕ) : ℕ :=
  (2 ^ bits - ∑ i, activeSizes bits i) / 2

/-- Six consecutive intervals, ordered by the four active operators, then `+I` and `−I`. -/
def sizes (bits : ℕ) (i : Fin 6) : ℕ :=
  Fin.addCases (motive := fun _ : Fin (4 + 2) => ℕ)
    (activeSizes bits) (fun _ => fillerSize bits) i

@[simp] theorem sizes_active (bits : ℕ) (i : Fin 4) :
    sizes bits (i.castAdd 2) = activeSizes bits i := Fin.addCases_left i

@[simp] theorem sizes_filler (bits : ℕ) (i : Fin 2) :
    sizes bits (i.natAdd 4) = fillerSize bits := Fin.addCases_right i

theorem sizes_sum (bits : ℕ) (hbits : 1 ≤ bits) : ∑ i, sizes bits i = 2 ^ bits := by
  rw [Fin.sum_univ_add (a := 4) (b := 2), Fin.sum_univ_two]
  simp only [sizes_active, sizes_filler, fillerSize, cvqcPrivate9_activeSizes_sum]
  have hAvail := activeSizes_sum_le bits
  rw [cvqcPrivate9_activeSizes_sum] at hAvail
  have hEven : 2 ∣ (2 : ℕ) ^ bits := Nat.pow_dvd_pow 2 hbits
  have hHalf := Nat.div_mul_cancel hEven
  omega

/-- Each active interval differs from its target size by less than two tickets. -/
theorem activeSizes_error (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 4) :
    |(activeSizes bits i : ℝ) - (2 : ℝ) ^ bits * coefficients i| < 2 := by
  by_cases hlarge : 3 ≤ bits
  · have hDiv : 8 ∣ (2 : ℕ) ^ bits := Nat.pow_dvd_pow 2 hlarge
    have hScaleNat : cvqcPrivate9_eighths bits * 8 = 2 ^ bits := Nat.div_mul_cancel hDiv
    have hScale : (2 : ℝ) ^ bits = (cvqcPrivate9_eighths bits : ℝ) * 8 := by
      exact_mod_cast hScaleNat.symm
    have hk := inverseSqrtTwoFloor_le (cvqcPrivate9_eighths bits)
    obtain ⟨hl, hu⟩ := inverseSqrtTwoFloor_bounds (cvqcPrivate9_eighths bits)
    rw [hScale, abs_lt]
    fin_cases i <;> simp [activeSizes, coefficients, Nat.cast_sub hk] <;>
      constructor <;> linarith only [hl, hu]
  · have hSmall : bits = 1 ∨ bits = 2 := by omega
    rw [abs_lt]
    rcases hSmall with rfl | rfl <;> fin_cases i <;> constructor <;>
      norm_num [activeSizes, cvqcPrivate9_eighths, inverseSqrtTwoFloor, coefficients] <;>
      linarith only [inverseSqrtTwo_pos, inverseSqrtTwo_lt_one]

/-- Error bound on the normalized weight of one active interval. -/
theorem activeWeight_error (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 4) :
    |(sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i| <
      2 / (2 : ℝ) ^ bits := by
  have hDenom : (0 : ℝ) < 2 ^ bits := by positivity
  have hIdentity : (sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i =
      ((activeSizes bits i : ℝ) - (2 : ℝ) ^ bits * coefficients i) / (2 : ℝ) ^ bits := by
    rw [sizes_active]
    field_simp
  rw [hIdentity, abs_div, abs_of_pos hDenom, div_lt_div_iff_of_pos_right hDenom]
  exact activeSizes_error bits hbits i

/-- The sum of absolute errors on the four active weights. The filler weights agree
exactly, so their contributions cancel when weighted by opposite operators. -/
theorem activeWeight_totalError (bits : ℕ) (hbits : 1 ≤ bits) :
    ∑ i : Fin 4, |(sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i| <
      8 / (2 : ℝ) ^ bits := by
  calc
    _ < ∑ _ : Fin 4, 2 / (2 : ℝ) ^ bits :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => activeWeight_error bits hbits i)
    _ = _ := by simp; ring

end QSampVerif.DyadicTickets

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketEncoding


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

variable {α τ : Type*} [Fintype α] [Fintype τ] [DecidableEq α] [DecidableEq τ]

/-- Embed the data state with a specified ticket amplitude vector. -/
def ticketInclusion (f : τ → ℝ) : Matrix (α × τ) α ℝ :=
  Matrix.of fun p i => if p.1 = i then f p.2 else 0

private theorem cvqcPrivate10_blockDiagonal_mul_ticketInclusion (G : τ → Matrix α α ℝ) (f : τ → ℝ)
    (i j : α) (t : τ) :
    (Matrix.blockDiagonal G * ticketInclusion (α := α) f) (i, t) j = G t i j * f t := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ticketInclusion, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The initialized block of a ticket-indexed selection is the weighted matrix average. -/
theorem ticketInclusion_compress_blockDiagonal (G : τ → Matrix α α ℝ) (f : τ → ℝ) :
    (ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal G * ticketInclusion (α := α) f =
      ∑ t, (f t) ^ 2 • G t := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hPoint (p : α × τ) :
      (Matrix.blockDiagonal G * ticketInclusion (α := α) f) p j = G p.2 p.1 j * f p.2 :=
    cvqcPrivate10_blockDiagonal_mul_ticketInclusion G f p.1 j p.2
  rw [Finset.sum_comm]
  simp only [hPoint]
  simp only [Matrix.conjTranspose_apply, ticketInclusion, Matrix.of_apply, star_trivial,
    ite_mul, zero_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- A normalized ticket vector gives an isometric inclusion of data amplitudes. -/
theorem ticketInclusion_conjTranspose_mul_self (f : τ → ℝ) (hf : (∑ t, (f t) ^ 2) = 1) :
    (ticketInclusion (α := α) f)ᴴ * ticketInclusion (α := α) f = 1 := by
  have h := ticketInclusion_compress_blockDiagonal (fun _ : τ => (1 : Matrix α α ℝ)) f
  change (ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal (1 : τ → Matrix α α ℝ) *
    ticketInclusion (α := α) f = _ at h
  rwa [Matrix.blockDiagonal_one, Matrix.mul_one, ← Finset.sum_smul, hf, one_smul] at h

/-- Apply a preparation matrix to the ticket wires, keeping the data wires fixed. -/
def ticketRegisterMap (H : Matrix τ τ ℝ) : Matrix (α × τ) (α × τ) ℝ :=
  localMatrixWithSpectators (Equiv.prodComm α τ) H

omit [DecidableEq τ] in
theorem ticketRegisterMap_mul_ticketInclusion (H : Matrix τ τ ℝ) (f : τ → ℝ) :
    ticketRegisterMap (α := α) H * (ticketInclusion (α := α) f : Matrix (α × τ) α ℝ) =
      ticketInclusion (H *ᵥ f) := by
  ext ⟨i, t⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ticketRegisterMap, localMatrixWithSpectators, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply, Equiv.prodComm_apply, ticketInclusion, Matrix.of_apply,
    ite_mul, zero_mul, Matrix.mulVec, dotProduct]
  split <;> simp_all

/-- Prepare the ticket, select the corresponding data gate, then undo the preparation. -/
def ticketSelectEncoding (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ) :
    Matrix (α × τ) (α × τ) ℝ :=
  (ticketRegisterMap (α := α) H)ᴴ * Matrix.blockDiagonal G * ticketRegisterMap (α := α) H

theorem ticketRegisterMap_conjTranspose_mul_self (H : Matrix τ τ ℝ) (hH : Hᴴ * H = 1) :
    (ticketRegisterMap (α := α) H)ᴴ * ticketRegisterMap (α := α) H = 1 := by
  have hAdj : (ticketRegisterMap (α := α) H)ᴴ = ticketRegisterMap Hᴴ := by
    simp only [ticketRegisterMap, localMatrixWithSpectators, Matrix.conjTranspose_submatrix,
      Matrix.blockDiagonal_conjTranspose]
  rw [hAdj]
  change localMatrixWithSpectators (Equiv.prodComm α τ) Hᴴ *
    localMatrixWithSpectators (Equiv.prodComm α τ) H = _
  rw [← localMatrixWithSpectators_mul, hH, localMatrixWithSpectators_one]

/-- Preparation, selected orthogonal operators and unpreparation compose to an orthogonal
block encoding on the full register. -/
theorem ticketSelectEncoding_conjTranspose_mul_self
    (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ)
    (hH : Hᴴ * H = 1) (hG : ∀ t, (G t)ᴴ * G t = 1) :
    (ticketSelectEncoding H G)ᴴ * ticketSelectEncoding H G = 1 := by
  let M : Matrix (α × τ) (α × τ) ℝ := ticketRegisterMap H
  let D := Matrix.blockDiagonal G
  have hM : Mᴴ * M = 1 := ticketRegisterMap_conjTranspose_mul_self H hH
  have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
  have hD : Dᴴ * D = 1 := by
    simp only [D, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hG]
    exact Matrix.blockDiagonal_one
  change (Mᴴ * D * M)ᴴ * (Mᴴ * D * M) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M Mᴴ, hM', Matrix.one_mul, ← Matrix.mul_assoc Dᴴ D, hD,
    Matrix.one_mul, hM]

/-- When the prepared ticket amplitudes are uniform, the success block is the uniform
average of the selected operators. The selector can be implemented reversibly. -/
theorem ticketSelectEncoding_uniform_block (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ)
    (t₀ : τ) (c : ℝ) (hUniform : ∀ t, H t t₀ = c) :
    (ticketInclusion (α := α) (fun t => if t = t₀ then 1 else 0))ᴴ *
        ticketSelectEncoding H G * ticketInclusion (α := α) (fun t => if t = t₀ then 1 else 0) =
      ∑ t, c ^ 2 • G t := by
  let f : τ → ℝ := fun t => if t = t₀ then 1 else 0
  have hVec : H *ᵥ f = fun _ => c := by
    funext t
    simp only [Matrix.mulVec, dotProduct, f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hUniform]
  change (ticketInclusion (α := α) f)ᴴ * ticketSelectEncoding H G * ticketInclusion (α := α) f = _
  have hRewrite :
      (ticketInclusion (α := α) f)ᴴ * ticketSelectEncoding H G * ticketInclusion (α := α) f =
        (ticketRegisterMap (α := α) H * ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal G *
          (ticketRegisterMap (α := α) H * ticketInclusion (α := α) f) := by
    simp only [ticketSelectEncoding, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hRewrite, ticketRegisterMap_mul_ticketInclusion, hVec, ticketInclusion_compress_blockDiagonal]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DyadicRootRecurrence


set_option autoImplicit false

namespace QSampVerif.DyadicTickets

/-- The integer square-root prefix and its remainder. -/
structure RootState where
  root : ℕ
  remainder : ℕ

namespace RootState

/-- Search for the next root bit when the radicand is multiplied by four.
One subtraction with incoming borrow computes `remainder - root - 1`.
If it succeeds, the new remainder ends in the two bits `11`. Otherwise
the old remainder is shifted by two bits. -/
def step (s : RootState) : RootState :=
  if s.root < s.remainder then
    ⟨2 * s.root + 1, 4 * (s.remainder - s.root - 1) + 3⟩
  else
    ⟨2 * s.root, 4 * s.remainder⟩

theorem step_invariant (s : RootState) (h : s.remainder ≤ 2 * s.root) :
    s.step.root ^ 2 + s.step.remainder = 4 * (s.root ^ 2 + s.remainder) ∧
      s.step.remainder ≤ 2 * s.step.root := by
  by_cases hb : s.root < s.remainder
  · have hR : s.remainder = (s.remainder - s.root - 1) + s.root + 1 := by omega
    simp only [step, if_pos hb]
    constructor
    · nth_rw 2 [hR]
      ring
    · omega
  · simp only [step, if_neg hb]
    constructor
    · ring
    · omega

theorem root_is_sqrt (s : RootState) (h : s.remainder ≤ 2 * s.root) :
    s.root = Nat.sqrt (s.root ^ 2 + s.remainder) := by
  rw [Nat.eq_sqrt']
  exact ⟨Nat.le_add_right _ _, by nlinarith⟩

end RootState

/-- Binary restoring square root for the radicands `2 · 4^n`. -/
def rootPrefix : ℕ → RootState
  | 0 => ⟨1, 1⟩
  | n + 1 => (rootPrefix n).step

theorem rootPrefix_invariant (n : ℕ) :
    (rootPrefix n).root ^ 2 + (rootPrefix n).remainder = 2 * 4 ^ n ∧
      (rootPrefix n).remainder ≤ 2 * (rootPrefix n).root := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hValue, hRemainder⟩ := (rootPrefix n).step_invariant ih.2
    rw [ih.1] at hValue
    exact ⟨by rw [rootPrefix, hValue, pow_succ]; ring, hRemainder⟩

/-- The two registers require only a linear number of bits in the precision. -/
theorem rootPrefix_bounds (n : ℕ) :
    (rootPrefix n).root < 2 ^ (n + 1) ∧ (rootPrefix n).remainder < 2 ^ (n + 2) := by
  have hRoot : (rootPrefix n).root < 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rootPrefix, pow_succ]
      unfold RootState.step
      split <;> dsimp only <;> omega
  have hRemainder := (rootPrefix_invariant n).2
  refine ⟨hRoot, ?_⟩
  change (rootPrefix n).remainder < 2 ^ ((n + 1) + 1)
  rw [pow_succ]
  omega

/-- A binary algorithm for the floor of `2^precision / √2`. -/
def powerInverseSqrtTwoFloor : ℕ → ℕ
  | 0 => 0
  | n + 1 => (rootPrefix n).root

theorem powerInverseSqrtTwoFloor_eq (n : ℕ) :
    powerInverseSqrtTwoFloor n = inverseSqrtTwoFloor (2 ^ n) := by
  cases n with
  | zero => decide
  | succ n =>
    have hBase : ((2 : ℕ) ^ n) ^ 2 = 4 ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      rfl
    have hPow : ((2 : ℕ) ^ (n + 1)) ^ 2 = 2 * (2 * 4 ^ n) := by
      rw [pow_succ (2 : ℕ) n, mul_pow, hBase]
      ring
    have h := (rootPrefix n).root_is_sqrt (rootPrefix_invariant n).2
    rw [(rootPrefix_invariant n).1] at h
    simpa only [powerInverseSqrtTwoFloor, inverseSqrtTwoFloor, hPow,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h

/-- The exact rounded term in the ticket sizes can be computed by the restoring recurrence. -/
theorem inverseSqrtTwoFloor_eighth_eq (bits : ℕ) (hbits : 3 ≤ bits) :
    inverseSqrtTwoFloor (2 ^ bits / 8) = powerInverseSqrtTwoFloor (bits - 3) := by
  rw [powerInverseSqrtTwoFloor_eq]
  have hPower : (2 : ℕ) ^ bits = 8 * 2 ^ (bits - 3) := by
    change (2 : ℕ) ^ bits = 2 ^ 3 * 2 ^ (bits - 3)
    rw [← pow_add (2 : ℕ) 3, show 3 + (bits - 3) = bits by omega]
  rw [hPower, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

end QSampVerif.DyadicTickets

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeParameters


set_option autoImplicit false

namespace QSampVerif

/-- The side length of the square preparation grid, rounded up to supply at least `n` qubits. -/
def preparationGridSide (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1

/-- The grid side is the least natural with square at least the required preparation count. -/
theorem preparationGridSide_le_iff (n r : ℕ) : preparationGridSide n ≤ r ↔ n ≤ r ^ 2 := by
  unfold preparationGridSide
  split_ifs with hs
  · constructor
    · intro h
      exact hs.symm.le.trans (Nat.pow_le_pow_left h 2)
    · intro h
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hs.le.trans h)
  · constructor
    · intro hr
      exact (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hr 2)
    · intro hr
      by_contra! h
      have hSmall : r ≤ n.sqrt := by omega
      exact hs (le_antisymm (Nat.sqrt_le' n) (hr.trans (Nat.pow_le_pow_left hSmall 2)))

/-- The square number `K` in Protocol 14.1 supplies at least `max m d` preparations and is
strictly smaller than four times that count when it is positive. -/
theorem preparationGrid_size_bounds (n : ℕ) (hn : 0 < n) :
    n ≤ preparationGridSide n ^ 2 ∧ preparationGridSide n ^ 2 < 4 * n := by
  refine ⟨(preparationGridSide_le_iff _ _).mp le_rfl, ?_⟩
  unfold preparationGridSide
  split_ifs with hs
  · rw [hs]
    omega
  · have hRoot : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
    have hFloor := Nat.sqrt_le' n
    calc
      (n.sqrt + 1) ^ 2 ≤ (2 * n.sqrt) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * n.sqrt ^ 2 := by ring
      _ < 4 * n := by omega

/-- The distillation parameters in Section 14 satisfy the tree capacity condition
for `d = 8 μ`, `h = μ^3`, and depth `⌈log₂(h + 2d + 1)⌉`. For either tree arity in the
protocol, the number of leaves is bounded by a polynomial in `μ`. -/
theorem distillation_capacity_and_leaf_bound (μ : ℕ) (hμ : 1 ≤ μ) (b : ℕ) (hb : b ≤ 16) :
    let d := 8 * μ
    let h := μ ^ 3
    let depth := Nat.clog 2 (h + 2 * d + 1)
    h + 2 * d < 2 ^ depth ∧ b ^ depth ≤ (36 * μ ^ 3) ^ 4 := by
  dsimp only
  set n := μ ^ 3 + 2 * (8 * μ) + 1
  set depth := Nat.clog 2 n
  have hn : 1 < n := by dsimp [n]; omega
  have hDepth := Nat.clog_pos (by decide : 1 < 2) hn
  have hCover : n ≤ 2 ^ depth := Nat.le_pow_clog (by decide) n
  have hPrev : 2 ^ (depth - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn
  have hDepthEq : depth = depth - 1 + 1 := by omega
  have hPower : 2 ^ depth = 2 ^ (depth - 1) * 2 := by
    conv_lhs => rw [hDepthEq, pow_succ]
  have hUpper : 2 ^ depth ≤ 2 * n := by omega
  have hμcube : μ ≤ μ ^ 3 := by
    calc
      μ = μ * 1 := by simp
      _ ≤ μ * μ ^ 2 := by gcongr; exact Nat.one_le_pow 2 μ hμ
      _ = μ ^ 3 := by ring
  have hnUpper : n ≤ 18 * μ ^ 3 := by dsimp [n]; omega
  constructor
  · change n - 1 < 2 ^ depth
    omega
  · calc
      b ^ depth ≤ 16 ^ depth := Nat.pow_le_pow_left hb _
      _ = (2 ^ depth) ^ 4 := by rw [show 16 = 2 ^ 4 by decide, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (36 * μ ^ 3) ^ 4 := by
        apply Nat.pow_le_pow_left _ 4
        omega

/-- The concatenation level of Section 14 is positive for a security scale of at least two.
It gives distance at least `μ^3` and block length strictly below `7 μ^6`. -/
theorem authentication_code_parameter_bounds (μ : ℕ) (hμ : 2 ≤ μ) :
    let v := Nat.clog 3 (μ ^ 3)
    1 ≤ v ∧ μ ^ 3 ≤ 3 ^ v ∧ 7 ^ v < 7 * μ ^ 6 := by
  dsimp only
  set v := Nat.clog 3 (μ ^ 3)
  have hCube : 1 < μ ^ 3 := by
    exact (by decide : 1 < (2 : ℕ) ^ 3).trans_le (Nat.pow_le_pow_left hμ 3)
  have hv : 0 < v := Nat.clog_pos (by decide) hCube
  have hPrev : 3 ^ (v - 1) < μ ^ 3 := Nat.pow_pred_clog_lt_self (by decide) hCube
  have hLength : 7 ^ v = 7 * 7 ^ (v - 1) := by
    nth_rw 1 [show v = v - 1 + 1 by omega]
    rw [pow_succ']
  refine ⟨hv, Nat.le_pow_clog (by decide) _, ?_⟩
  calc
    7 ^ v = 7 * 7 ^ (v - 1) := hLength
    _ ≤ 7 * (3 ^ (v - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (v - 1), pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ < 7 * (μ ^ 3) ^ 2 := by gcongr
    _ = 7 * μ ^ 6 := by rw [← pow_mul]

/-- The coefficient budget in Section 14 is bounded by using `K^j` for each binomial
coefficient and the common exponent `d` for every term. -/
theorem source_weight_le (K d t : ℕ) (hK : 1 ≤ K) :
    2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j) ≤
      2 ^ (t + 1) * d * (2 ^ 60 * K) ^ d := by
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _j ∈ Finset.range d, (2 ^ 60 * K) ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        K.choose j * (2 ^ 60) ^ j ≤ K ^ j * (2 ^ 60) ^ j :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow K j)
        _ = (2 ^ 60 * K) ^ j := by rw [mul_pow, mul_comm]
        _ ≤ (2 ^ 60 * K) ^ d := by
          apply pow_le_pow_right₀
          · exact Nat.mul_pos (by decide) hK
          · exact (Finset.mem_range.mp hj).le
    _ = _ := by simp

/-- The combined preparation and authentication error in Section 14 has a common
exponential factor as soon as the preparation cutoff and code distance are at least `μ^3`. -/
theorem native_error_le (μ h distance J M : ℕ) (hh : μ ^ 3 ≤ h)
    (hDistance : μ ^ 3 ≤ distance) :
    2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance ≤
      (2 * J + M : ℝ) * Real.exp (-(μ : ℝ) ^ 3 / 16) := by
  have hH : (μ : ℝ) ^ 3 ≤ h := by exact_mod_cast hh
  have hD : (μ : ℝ) ^ 3 ≤ distance := by exact_mod_cast hDistance
  have hPrep : Real.exp (-(h : ℝ) / 16) ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hBase : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hAuth : (2 / 3 : ℝ) ^ distance ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) := by
    calc
      _ ≤ Real.exp (-(1 / 3)) ^ distance := pow_le_pow_left₀ (by norm_num) hBase _
      _ = Real.exp (-(distance : ℝ) / 3) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) distance])
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hPrep (by positivity))
    (mul_le_mul_of_nonneg_left hAuth (Nat.cast_nonneg _))

private theorem cvqcPrivate12_pow_le_exp_mul {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ Real.exp a) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx hxa n

/-- An explicit version of the weighted native error estimate in Section 14. If the counts
`K` and `2J + M` are at most `e^(B μ)`, the coefficient budget contributes a quadratic
exponent while preparation and authentication contribute a negative cubic exponent. -/
theorem weighted_native_error_le (μ K h distance J M : ℕ) (B : ℝ)
    (hμ : 1 ≤ μ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hCountK : (K : ℝ) ≤ Real.exp (B * μ))
    (hCounts : (2 * J + M : ℝ) ≤ Real.exp (B * μ))
    (hh : μ ^ 3 ≤ h) (hDistance : μ ^ 3 ≤ distance) :
    let d := 8 * μ
    let t := 256 * d
    let W : ℕ := 2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j)
    (16 : ℝ) ^ d * W *
      (2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance) ≤
      Real.exp ((2569 + 9 * B) * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) := by
  dsimp only
  set d := 8 * μ
  set t := 256 * d
  set W : ℕ := 2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j)
  have hMu : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hd : (d : ℝ) = 8 * μ := by norm_num [d]
  have ht : (t : ℝ) = 256 * d := by norm_num [t]
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hSixteen : (16 : ℝ) ^ d ≤ Real.exp ((d : ℝ) * 4) := by
    apply cvqcPrivate12_pow_le_exp_mul (by norm_num)
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num, Nat.cast_ofNat, mul_one] using
      cvqcPrivate12_pow_le_exp_mul (by norm_num : 0 ≤ (2 : ℝ)) hTwo 4
  have hSixty : (2 : ℝ) ^ 60 * K ≤ Real.exp (60 + B * μ) := by
    rw [Real.exp_add]
    apply mul_le_mul (cvqcPrivate12_pow_le_exp_mul (by norm_num) hTwo 60 |>.trans_eq (by norm_num)) hCountK
    · positivity
    · positivity
  have hW : (W : ℝ) ≤ (2 : ℝ) ^ (t + 1) * d * ((2 : ℝ) ^ 60 * K) ^ d := by
    exact_mod_cast source_weight_le K d t hK
  have hT : (2 : ℝ) ^ (t + 1) ≤ Real.exp (t + 1) := by
    simpa using cvqcPrivate12_pow_le_exp_mul (by norm_num) hTwo (t + 1)
  have hD : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hWExp : (W : ℝ) ≤ Real.exp ((t + 1 : ℝ) + d + d * (60 + B * μ)) := by
    calc
      _ ≤ (2 : ℝ) ^ (t + 1) * d * ((2 : ℝ) ^ 60 * K) ^ d := hW
      _ ≤ Real.exp (t + 1) * Real.exp d * Real.exp (d * (60 + B * μ)) := by
        gcongr with _
        exact cvqcPrivate12_pow_le_exp_mul (by positivity) hSixty d
      _ = _ := by simp only [← Real.exp_add]
  have hNative : 2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance ≤
      Real.exp (B * μ - (μ : ℝ) ^ 3 / 16) := by
    refine (native_error_le μ h distance J M hh hDistance).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    rw [show -(μ : ℝ) ^ 3 / 16 = -((μ : ℝ) ^ 3 / 16) by ring]
    exact mul_le_mul_of_nonneg_right hCounts (Real.exp_pos _).le
  calc
    _ ≤ Real.exp ((d : ℝ) * 4) * Real.exp ((t + 1 : ℝ) + d + d * (60 + B * μ)) *
        Real.exp (B * μ - (μ : ℝ) ^ 3 / 16) := by gcongr
    _ = Real.exp ((d : ℝ) * 4 + ((t + 1 : ℝ) + d + d * (60 + B * μ)) +
        (B * μ - (μ : ℝ) ^ 3 / 16)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [ht, hd]
      have hMuSq : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
      have hBMu := mul_le_mul_of_nonneg_left hMuSq hB
      nlinarith

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ObliviousAmplification


set_option autoImplicit false

namespace QSampVerif

/-- Reflect across the complement of the initial workspace, apply the inverse gate,
and reflect again. The final sign makes the success block positive at half scale. This is
the single-step robust oblivious amplification of Berry et al., arXiv:1412.4687, Eq. (16). -/
def obliviousAmplifier {R : Type*} [Ring R] (U V P : R) : R :=
  -(U * (1 - 2 * P) * V * (1 - 2 * P) * U)

private theorem cvqcPrivate13_compress_obliviousAmplifier {R : Type*} [Ring R] (U V P : R)
    (hUV : U * V = 1) (hVU : V * U = 1) (hP : P * P = P) :
    P * obliviousAmplifier U V P * P =
      3 • (P * U * P) - 4 • ((P * U * P) * (P * V * P) * (P * U * P)) := by
  simp only [obliviousAmplifier]
  have hInner : U * (1 - 2 * P) * V * (1 - 2 * P) * U =
      U * V * U - 2 * (U * P * V * U) - 2 * (U * V * P * U) + 4 * (U * P * V * P * U) := by
    noncomm_ring
  have hUPVU : U * P * V * U = U * P := by rw [mul_assoc (U * P), hVU, mul_one]
  rw [hInner, hUPVU, hUV, one_mul, one_mul]
  have hProj (W : R) : P * (P * W) = P * W := by rw [← mul_assoc, hP]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hProj, hP]
  noncomm_ring
  simp only [hProj]
  abel

section Matrix

open scoped Matrix

/-- The accepted workspace block after one step of oblivious amplitude amplification.
`J` initializes the workspace and `R` extracts that workspace component. -/
theorem obliviousAmplifier_success_block {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U V : Matrix β β ℝ)
    (J : Matrix β α ℝ) (R : Matrix α β ℝ)
    (hUV : U * V = 1) (hVU : V * U = 1) (hRJ : R * J = 1) :
    R * obliviousAmplifier U V (J * R) * J =
      3 • (R * U * J) - 4 • ((R * U * J) * (R * V * J) * (R * U * J)) := by
  let P := J * R
  have hProj (W : Matrix α α ℝ) : R * (J * W) = W := by
    rw [← Matrix.mul_assoc, hRJ, Matrix.one_mul]
  have hP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc J R, ← Matrix.mul_assoc R J, hRJ, Matrix.one_mul]
  have hRP : R * P = R := by
    dsimp [P]
    rw [← Matrix.mul_assoc, hRJ, Matrix.one_mul]
  have hPJ : P * J = J := by
    dsimp [P]
    rw [Matrix.mul_assoc, hRJ, Matrix.mul_one]
  have hRProj (W : Matrix β α ℝ) : R * (P * W) = R * W := by
    rw [← Matrix.mul_assoc, hRP]
  calc
    _ = R * (P * obliviousAmplifier U V P * P) * J := by
      simp only [Matrix.mul_assoc, hPJ, hRProj]
      rfl
    _ = _ := by
      rw [cvqcPrivate13_compress_obliviousAmplifier U V P hUV hVU hP]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        P, Matrix.mul_assoc, hRJ, Matrix.mul_one, hProj]

end Matrix

open scoped InnerProductSpace

/-- Approximation in the accepted block controls the entire amplified state, including any
workspace leakage. `read` is adjoint to workspace initialization. -/
theorem norm_initialized_sub_le_of_compressed_error
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (read : F → E)
    (hPair : ∀ v x, ⟪v, init x⟫_ℝ = ⟪read v, x⟫_ℝ)
    (ideal : E →ₗᵢ[ℝ] E) (actual : F →ₗᵢ[ℝ] F) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x, ‖read (actual (init x)) - ideal x‖ ≤ ε * ‖x‖) (x : E) :
    ‖actual (init x) - init (ideal x)‖ ≤ Real.sqrt (2 * ε) * ‖x‖ := by
  let v := actual (init x)
  let y := ideal x
  have hy : ‖y‖ = ‖x‖ := ideal.norm_map x
  have hv : ‖v‖ = ‖x‖ := (actual.norm_map (init x)).trans (init.norm_map x)
  have hCross : ⟪read v - y, y⟫_ℝ = ⟪read v, y⟫_ℝ - ‖x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hy]
  have hInner : |⟪read v - y, y⟫_ℝ| ≤ ε * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖read v - y‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (hError x) (norm_nonneg _)
      _ = _ := by rw [hy]; ring
  change ‖v - init y‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, hPair, hv, init.norm_map, hy]
  have hlower := (neg_le_neg hInner).trans (neg_abs_le _)
  rw [hCross] at hlower
  nlinarith only [hlower]


/-- The polynomial realized by the successful workspace block. -/
def obliviousSignal {A : Type*} [Ring A] [Star A] [SMul ℝ A] (B : A) : A :=
  (3 : ℝ) • B - (4 : ℝ) • (B * star B * B)

/-- At scale one-half the amplified signal is the original isometry. -/
theorem obliviousSignal_half {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (A₀ : A) (hA : star A₀ * A₀ = 1) :
    obliviousSignal ((1 / 2 : ℝ) • A₀) = A₀ := by
  have hTriple : ((1 / 2 : ℝ) • A₀) * star ((1 / 2 : ℝ) • A₀) * ((1 / 2 : ℝ) • A₀) =
      (1 / 8 : ℝ) • A₀ := by
    simp only [star_smul, star_trivial, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, mul_assoc, hA, mul_one]
    norm_num
  rw [obliviousSignal, hTriple]
  simp only [smul_smul, ← sub_smul]
  norm_num

private theorem cvqcPrivate13_norm_mul3_le {A : Type*} [NormedRing A] (a b c : A) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- Amplification is Lipschitz on contraction blocks. -/
theorem norm_obliviousSignal_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [NormedStarGroup A] (B C : A) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖obliviousSignal B - obliviousSignal C‖ ≤ 15 * ‖B - C‖ := by
  have hTriple : B * star B * B - C * star C * C =
      (B - C) * star B * B + C * (star B - star C) * B + C * star C * (B - C) := by
    noncomm_ring
  have hStarB : ‖star B‖ ≤ 1 := by simpa only [norm_star]
  have hStarC : ‖star C‖ ≤ 1 := by simpa only [norm_star]
  have h₁ : ‖(B - C) * star B * B‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖B - C‖ * ‖star B‖ * ‖B‖ := cvqcPrivate13_norm_mul3_le _ _ _
      _ ≤ ‖B - C‖ * 1 * 1 := by gcongr
      _ = _ := by simp
  have h₂ : ‖C * (star B - star C) * B‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖C‖ * ‖star B - star C‖ * ‖B‖ := cvqcPrivate13_norm_mul3_le _ _ _
      _ ≤ 1 * ‖B - C‖ * 1 := by
        rw [← star_sub, norm_star]
        gcongr
      _ = _ := by simp
  have h₃ : ‖C * star C * (B - C)‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖C‖ * ‖star C‖ * ‖B - C‖ := cvqcPrivate13_norm_mul3_le _ _ _
      _ ≤ 1 * 1 * ‖B - C‖ := by gcongr
      _ = _ := by simp
  have hTripleBound : ‖B * star B * B - C * star C * C‖ ≤ 3 * ‖B - C‖ := by
    rw [hTriple]
    calc
      _ ≤ ‖(B - C) * star B * B‖ + ‖C * (star B - star C) * B‖ + ‖C * star C * (B - C)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [h₁, h₂, h₃]
  have hDiff : obliviousSignal B - obliviousSignal C =
      (3 : ℝ) • (B - C) - (4 : ℝ) • (B * star B * B - C * star C * C) := by
    simp only [obliviousSignal, smul_sub]
    abel
  rw [hDiff]
  calc
    _ ≤ ‖(3 : ℝ) • (B - C)‖ + ‖(4 : ℝ) • (B * star B * B - C * star C * C)‖ := norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith only [hTripleBound]

/-- Error on a contraction block transfers to the success amplitude at half scale. -/
theorem norm_obliviousSignal_sub_isometry_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [NormedStarGroup A] [StarModule ℝ A]
    (B A₀ : A) (hB : ‖B‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (hIso : star A₀ * A₀ = 1) :
    ‖obliviousSignal B - A₀‖ ≤ 15 * ‖B - (1 / 2 : ℝ) • A₀‖ := by
  nth_rw 1 [← obliviousSignal_half A₀ hIso]
  have hHalf : ‖(1 / 2 : ℝ) • A₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith only [hA₀]
  exact norm_obliviousSignal_sub_le B ((1 / 2 : ℝ) • A₀) hB hHalf


/-- An operator-norm form of the leakage bound on the initialized workspace. -/
theorem opNorm_initialized_sub_le_of_compressed_error
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (read : F → E)
    (hPair : ∀ v x, ⟪v, init x⟫_ℝ = ⟪read v, x⟫_ℝ)
    (ideal : E →ₗᵢ[ℝ] E) (actual : F →ₗᵢ[ℝ] F) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x, ‖read (actual (init x)) - ideal x‖ ≤ ε * ‖x‖) :
    ‖actual.toContinuousLinearMap.comp init.toContinuousLinearMap -
      init.toContinuousLinearMap.comp ideal.toContinuousLinearMap‖ ≤ Real.sqrt (2 * ε) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  exact norm_initialized_sub_le_of_compressed_error init read hPair ideal actual ε hε hError x

/-- Compare an exact circuit with a circuit that may leak from its initialized workspace.
The approximation hypotheses concern only states in the initialized subspace. -/
theorem norm_initialized_gateSequence_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (gates : List ((E →ₗᵢ[ℝ] E) × (F →ₗᵢ[ℝ] F)))
    (error : ((E →ₗᵢ[ℝ] E) × (F →ₗᵢ[ℝ] F)) → ℝ)
    (hError : ∀ p ∈ gates, ∀ x, ‖p.2 (init x) - init (p.1 x)‖ ≤ error p * ‖x‖)
    (x : E) (v : F) :
    ‖gates.foldl (fun w p => p.2 w) v - init (gates.foldl (fun w p => p.1 w) x)‖ ≤
      ‖v - init x‖ + (gates.map error).sum * ‖x‖ := by
  induction gates generalizing x v with
  | nil => simp
  | cons p tail ih =>
    have hStep : ‖p.2 v - init (p.1 x)‖ ≤ ‖v - init x‖ + error p * ‖x‖ := by
      rw [show p.2 v - init (p.1 x) =
          p.2 (v - init x) + (p.2 (init x) - init (p.1 x)) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [p.2.norm_map]
      exact add_le_add le_rfl (hError p List.mem_cons_self x)
    have hTail := ih (fun q hq => hError q (List.mem_cons_of_mem p hq)) (p.1 x) (p.2 v)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine hTail.trans ?_
    rw [p.1.norm_map, add_mul]
    linarith only [hStep]


open scoped Matrix Matrix.Norms.L2Operator

private theorem cvqcPrivate13_inner_matrix_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ)
    (v : EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) :
    ⟪v, Matrix.toEuclideanLin J x⟫_ℝ = ⟪Matrix.toEuclideanLin Jᴴ v, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change (J *ᵥ x.ofLp) ⬝ᵥ v.ofLp = x.ofLp ⬝ᵥ (Jᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm (J *ᵥ x.ofLp) v.ofLp]
  exact (Matrix.dotProduct_transpose_mulVec J x.ofLp v.ofLp).symm

private noncomputable def cvqcPrivate13_matrixLinearIsometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1) :
    EuclideanSpace ℝ α →ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toLinearMap := Matrix.toEuclideanLin J
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, cvqcPrivate13_inner_matrix_apply]
    have hId : Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin J x) = x := by
      apply WithLp.ofLp_injective 2
      change Jᴴ *ᵥ (J *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
    rw [hId]

private theorem cvqcPrivate13_matrixLinearIsometry_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1)
    (v : EuclideanSpace ℝ α) : cvqcPrivate13_matrixLinearIsometry J hJ v = Matrix.toEuclideanLin J v := rfl

private theorem cvqcPrivate13_opNorm_matrix_le_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (cvqcPrivate13_matrixLinearIsometry J hJ).norm_map v |>.le

private theorem cvqcPrivate13_star_mul_self_obliviousAmplifier {A : Type*} [Ring A] [StarRing A]
    (U P : A) (hU : star U * U = 1) (hU' : U * star U = 1)
    (hP : P * P = P) (hP' : star P = P) :
    star (obliviousAmplifier U (star U) P) * obliviousAmplifier U (star U) P = 1 := by
  let S := 1 - 2 * P
  have hSStar : star S = S := by
    simp only [S, star_sub, star_one, star_mul, star_ofNat, hP']
    noncomm_ring
  have hS : star S * S = 1 := by
    rw [hSStar]
    have hExpansion : S * S = 1 - 4 * P + 4 * (P * P) := by
      dsimp only [S]
      noncomm_ring
    rw [hExpansion, hP]
    abel
  have hV : star (star U) * star U = 1 := by rwa [star_star]
  have hMul (X Y : A) (hX : star X * X = 1) (hY : star Y * Y = 1) :
      star (X * Y) * (X * Y) = 1 := by
    rw [star_mul, mul_assoc (star Y), ← mul_assoc (star X), hX, one_mul, hY]
  change star (-(U * S * star U * S * U)) * -(U * S * star U * S * U) = 1
  rw [star_neg, neg_mul_neg]
  exact hMul _ U (hMul _ S (hMul _ (star U) (hMul U S hU hS) hV) hS) hU

/-- An orthogonal block encoding near half an orthogonal target yields a full initialized
amplitude error at most `√(30δ)` after one oblivious amplitude amplification step. -/
theorem norm_obliviousAmplifier_initialized_sub_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix β β ℝ) (J : Matrix β α ℝ) (A : Matrix α α ℝ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hJ : Jᴴ * J = 1) (hA : Aᴴ * A = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hApprox : ‖Jᴴ * U * J - (1 / 2 : ℝ) • A‖ ≤ δ)
    (x : EuclideanSpace ℝ α) :
    ‖Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) -
      Matrix.toEuclideanLin J (Matrix.toEuclideanLin A x)‖ ≤ Real.sqrt (30 * δ) * ‖x‖ := by
  let P := J * Jᴴ
  let W := obliviousAmplifier U Uᴴ P
  let B := Jᴴ * U * J
  have hP : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hP' : star P = P := by
    change (J * Jᴴ)ᴴ = J * Jᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hW : Wᴴ * W = 1 := cvqcPrivate13_star_mul_self_obliviousAmplifier U P hU hU' hP hP'
  have hBStar : Jᴴ * Uᴴ * J = star B := by
    change Jᴴ * Uᴴ * J = (Jᴴ * U * J)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hSignal : Jᴴ * W * J = obliviousSignal B := by
    rw [show Jᴴ * W * J = Jᴴ * obliviousAmplifier U Uᴴ (J * Jᴴ) * J by rfl,
      obliviousAmplifier_success_block U Uᴴ J Jᴴ hU' hU hJ, hBStar]
    change (3 : ℕ) • B - (4 : ℕ) • (B * star B * B) = _
    norm_num [obliviousSignal, ← Nat.cast_smul_eq_nsmul ℝ]
  have hB : ‖B‖ ≤ 1 := by
    have hJ₁ := cvqcPrivate13_opNorm_matrix_le_one J hJ
    have hJ₂ : ‖Jᴴ‖ ≤ 1 := Matrix.l2_opNorm_conjTranspose J ▸ hJ₁
    have hU₁ := cvqcPrivate13_opNorm_matrix_le_one U hU
    calc
      _ ≤ (‖Jᴴ‖ * ‖U‖) * ‖J‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = _ := by norm_num
  have hAmplifiedError : ‖Jᴴ * W * J - A‖ ≤ 15 * δ := by
    rw [hSignal]
    exact (norm_obliviousSignal_sub_isometry_le B A hB (cvqcPrivate13_opNorm_matrix_le_one A hA) hA).trans
      (mul_le_mul_of_nonneg_left hApprox (by norm_num))
  have hStateBound (v : EuclideanSpace ℝ α) :
      ‖Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin W (Matrix.toEuclideanLin J v)) -
        Matrix.toEuclideanLin A v‖ ≤ (15 * δ) * ‖v‖ := by
    have hOp := Matrix.l2_opNorm_mulVec (Jᴴ * W * J - A) v
    have hVec : Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin W (Matrix.toEuclideanLin J v)) -
        Matrix.toEuclideanLin A v = (EuclideanSpace.equiv α ℝ).symm ((Jᴴ * W * J - A) *ᵥ v.ofLp) := by
      apply WithLp.ofLp_injective 2
      change Jᴴ *ᵥ (W *ᵥ (J *ᵥ v.ofLp)) - A *ᵥ v.ofLp = (Jᴴ * W * J - A) *ᵥ v.ofLp
      simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hVec]
    exact hOp.trans (mul_le_mul_of_nonneg_right hAmplifiedError (norm_nonneg _))
  have hFull := norm_initialized_sub_le_of_compressed_error
    (cvqcPrivate13_matrixLinearIsometry J hJ) (Matrix.toEuclideanLin Jᴴ) (cvqcPrivate13_inner_matrix_apply J)
    (cvqcPrivate13_matrixLinearIsometry A hA) (cvqcPrivate13_matrixLinearIsometry W hW) (15 * δ) (by positivity) hStateBound x
  simpa only [cvqcPrivate13_matrixLinearIsometry_apply, W, P, show 2 * (15 * δ) = 30 * δ by ring] using hFull


section CleanEmbedding

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- When the compression of an isometry to a clean subspace is itself an isometry,
the ambient operator preserves that subspace exactly. -/
theorem mul_clean_embedding_of_compressed_isometry
    (U : Matrix γ γ ℝ) (K : Matrix γ β ℝ) (A : Matrix β β ℝ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1) (hA : Aᴴ * A = 1)
    (hCompression : Kᴴ * U * K = A) :
    U * K = K * A := by
  have hAdj : Kᴴ * Uᴴ * K = Aᴴ := by
    have h := congrArg Matrix.conjTranspose hCompression
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have hUU : (U * K)ᴴ * (U * K) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hK]
  have hUA : (U * K)ᴴ * (K * A) = 1 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (Kᴴ * Uᴴ) K A, hAdj, hA]
  have hAU : (K * A)ᴴ * (U * K) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Aᴴ Kᴴ, ← Matrix.mul_assoc Kᴴ U K,
      hCompression, hA]
  have hAA : (K * A)ᴴ * (K * A) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ K, hK, Matrix.one_mul, hA]
  have hGram : (U * K - K * A)ᴴ * (U * K - K * A) = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hUU, hUA, hAU, hAA]
    abel
  have hNorm := Matrix.l2_opNorm_conjTranspose_mul_self (U * K - K * A)
  rw [hGram, norm_zero] at hNorm
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hNorm.symm).elim id id))

omit [DecidableEq α] in
/-- An implemented reflection may differ outside the clean workspace. Its action on the
clean subspace suffices for the initialized oblivious amplification identity. -/
theorem obliviousAmplifier_eq_on_clean_embedding
    (U V F N : Matrix γ γ ℝ) (K : Matrix γ β ℝ) (J₀ : Matrix β α ℝ)
    (U₀ V₀ : Matrix β β ℝ)
    (hVU : V * U = 1) (hUV₀ : U₀ * V₀ = 1) (hK : Kᴴ * K = 1)
    (hU : U * K = K * U₀) (hF : F * K = K * (1 - 2 * (J₀ * J₀ᴴ))) (hN : N * K = -K) :
    N * (U * F * V * F * U) * (K * J₀) =
      obliviousAmplifier U V ((K * J₀) * (K * J₀)ᴴ) * (K * J₀) := by
  let R : Matrix γ γ ℝ := 1 - 2 * ((K * J₀) * (K * J₀)ᴴ)
  let R₀ : Matrix β β ℝ := 1 - 2 * (J₀ * J₀ᴴ)
  have hV : V * K = K * V₀ := by
    calc
      _ = (V * K) * (U₀ * V₀) := by rw [hUV₀, Matrix.mul_one]
      _ = (V * (K * U₀)) * V₀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hU, ← Matrix.mul_assoc V U K, hVU, Matrix.one_mul]
  have hProject : ((K * J₀) * (K * J₀)ᴴ) * K = K * (J₀ * J₀ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hK, Matrix.mul_one]
  have hR : R * K = K * R₀ := by
    simp only [R, R₀, two_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hProject]
  have hMove (A : Matrix γ γ ℝ) (B : Matrix β β ℝ) (h : A * K = K * B) (M : Matrix β α ℝ) :
      A * (K * M) = K * (B * M) := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hNMove (M : Matrix β α ℝ) : N * (K * M) = -(K * M) := by
    rw [← Matrix.mul_assoc, hN, Matrix.neg_mul]
  change N * (U * F * V * F * U) * (K * J₀) = -(U * R * V * R * U) * (K * J₀)
  simp only [Matrix.neg_mul, Matrix.mul_assoc, hMove U U₀ hU, hMove V V₀ hV,
    hMove F R₀ hF, hMove R R₀ hR, hNMove]

end CleanEmbedding

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SecurityParameters


set_option autoImplicit false

namespace QSampVerif







/-- Raising the security scale to a fixed integer power makes the scheme's subexponential
exponent at least cubic in that scale. -/
theorem crypto_security_exponent (μ b : ℕ) (a : ℝ) (hμ : 1 ≤ μ) (hb : 3 ≤ (b : ℝ) * a) :
    (μ : ℝ) ^ 3 ≤ ((μ ^ b : ℕ) : ℝ) ^ a := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  rw [← Real.rpow_natCast, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hμ : (1 : ℝ) ≤ μ) hb

/-- The security exponent can be chosen once for the scheme and used for every circuit size. -/
theorem exists_crypto_security_power (a : ℝ) (ha : 0 < a) : ∃ b : ℕ, 0 < b ∧ 3 < (b : ℝ) * a := by
  obtain ⟨b, hb⟩ := exists_nat_gt (3 / a)
  have hPower := (div_lt_iff₀ ha).mp hb
  refine ⟨b, ?_, hPower⟩
  by_contra! h
  have hZero : b = 0 := Nat.eq_zero_of_le_zero h
  norm_num [hZero] at hPower

/-- For every fixed quadratic overhead bound, the scheme at security parameter `μ^b`
covers simulations of that size and their aggregated error is at most `exp(-μ)`.
The threshold is uniform over all targets at or above the security scale. -/
theorem crypto_overhead_covered (a c₁ c₂ B : ℝ) (b κ₀ : ℕ) (hb₀ : 0 < b)
    (hb : 3 ≤ (b : ℝ) * a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      κ₀ ≤ μ ^ b ∧
      Real.exp (B * (μ : ℝ) ^ 2) ≤ Real.exp (c₁ * ((μ ^ b : ℕ) : ℝ) ^ a) ∧
      Real.exp (B * (μ : ℝ) ^ 2) * Real.exp (-(c₂ * ((μ ^ b : ℕ) : ℝ) ^ a)) ≤
        Real.exp (-(μ : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (B / c₁)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge ((B + 1) / c₂)
  refine ⟨max 1 (max κ₀ (max k₁ k₂)), ?_⟩
  intro μ hμ
  have hOne : 1 ≤ μ := le_trans (le_max_left ..) hμ
  have hK₀ : κ₀ ≤ μ := le_trans (le_max_left _ _)
    ((le_max_right 1 _).trans hμ)
  have hK₁ : k₁ ≤ μ := le_trans (le_max_left _ _)
    ((le_max_right κ₀ _).trans ((le_max_right 1 _).trans hμ))
  have hK₂ : k₂ ≤ μ := le_trans (le_max_right _ _)
    ((le_max_right κ₀ _).trans ((le_max_right 1 _).trans hμ))
  have hCube := crypto_security_exponent μ b a hOne hb
  have hOneR : (1 : ℝ) ≤ μ := by exact_mod_cast hOne
  have hSquare : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hFirst : B ≤ c₁ * μ := by
    have h := (div_le_iff₀ hc₁).mp (hk₁.trans (by exact_mod_cast hK₁ : (k₁ : ℝ) ≤ μ))
    linarith
  have hSecond : B + 1 ≤ c₂ * μ := by
    have h := (div_le_iff₀ hc₂).mp (hk₂.trans (by exact_mod_cast hK₂ : (k₂ : ℝ) ≤ μ))
    linarith
  have hFirstCube := mul_le_mul_of_nonneg_right hFirst (sq_nonneg (μ : ℝ))
  have hSecondCube := mul_le_mul_of_nonneg_right hSecond (sq_nonneg (μ : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left hCube hc₁.le
  have h₂ := mul_le_mul_of_nonneg_left hCube hc₂.le
  refine ⟨hK₀.trans (le_self_pow₀ hOne hb₀.ne'), Real.exp_le_exp.mpr (by nlinarith), ?_⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- The eventual linear exponent for the native error, once the cubic decay dominates
the quadratic overhead and any fixed multiplier. -/
theorem cubic_decay_le_exp (A C : ℝ) (hC : 0 ≤ C) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      C * Real.exp (A * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (16 * (A + C + 1))
  refine ⟨max 1 k, ?_⟩
  intro μ hμ
  have hOne : (1 : ℝ) ≤ μ := by exact_mod_cast (le_trans (le_max_left 1 k) hμ)
  have hkμ : (k : ℝ) ≤ μ := by exact_mod_cast (le_trans (le_max_right 1 k) hμ)
  have hSquare : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hCube := mul_le_mul_of_nonneg_right (hk.trans hkμ) (sq_nonneg (μ : ℝ))
  have hCSquare := mul_le_mul_of_nonneg_left (show 1 ≤ (μ : ℝ) ^ 2 by linarith) hC
  calc
    _ ≤ Real.exp C * Real.exp (A * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C]) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)

/-- A fixed sum of errors at the paper's security scale has a common exponential rate
in `lam`, even when the entry threshold depends on the prover or distinguisher polynomial. -/
theorem sum_exp_protocolScale_le {I : Type*} [Fintype I] (ε : I → ℝ) (lam g : ℕ)
    (hLam : 2 * Fintype.card I ≤ lam) (hε : ∀ i, ε i ≤ Real.exp (-(protocolScale lam g : ℝ))) :
    (∑ i, ε i) ≤ Real.exp (-((1 / 2 : ℝ) * lam)) := by
  have hScale : (lam : ℝ) ≤ protocolScale lam g := by
    exact_mod_cast (by unfold protocolScale; omega : lam ≤ protocolScale lam g)
  have hCount : (Fintype.card I : ℝ) ≤ (lam : ℝ) / 2 := by
    have h := (show (2 : ℝ) * Fintype.card I ≤ lam by exact_mod_cast hLam)
    linarith
  calc
    _ ≤ (Fintype.card I : ℝ) * Real.exp (-(protocolScale lam g : ℝ)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hε i)
    _ ≤ Real.exp ((lam : ℝ) / 2) * Real.exp (-(lam : ℝ)) :=
      mul_le_mul (by linarith [Real.add_one_le_exp ((lam : ℝ) / 2)])
        (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_IdealSource


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- Trace out the extracted data register, retaining the flag and memory. -/
def traceExtracted {Q R : Type*} [Fintype Q]
    (X : Matrix (Q × R) (Q × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun u v => ∑ q : Q, X (q, u) (q, v)

/-- The partial trace preserves the total trace on arbitrary matrices. -/
theorem traceExtracted_trace {Q R : Type*} [Fintype Q] [Fintype R]
    (X : Matrix (Q × R) (Q × R) ℂ) : (traceExtracted X).trace = X.trace := by
  change (∑ r : R, ∑ q : Q, X (q, r) (q, r)) = ∑ p : Q × R, X p p
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p : Q × R => X p p)).symm

/-- Computational-basis projector onto one conjugation flag sector. -/
def flagProjector (M : Type*) [DecidableEq M] (b : Bool) : Matrix (Bool × M) (Bool × M) ℂ :=
  Matrix.diagonal fun p => if p.1 = b then 1 else 0

theorem flagProjector_mul {M : Type*} [Fintype M] [DecidableEq M] (b c : Bool) :
    flagProjector M b * flagProjector M c = if b = c then flagProjector M b else 0 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  rcases b with _ | _ <;> rcases c with _ | _ <;> cases u <;> cases v <;>
    simp [flagProjector, Matrix.diagonal_apply, Prod.ext_iff]

/-- One of the remaining-memory maps in Section 12, applied to the output of the fixed
reference channel. Its definition depends only on that output and the flag bit. -/
noncomputable def sourceMemorySector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b : Bool) : Matrix (Bool × M) (Bool × M) ℂ :=
  flagProjector M b * traceExtracted X * flagProjector M b

private theorem cvqcPrivate15_flagProjector_mul_sector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b c : Bool) :
    flagProjector M b * sourceMemorySector X c = if b = c then sourceMemorySector X c else 0 := by
  unfold sourceMemorySector
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, flagProjector_mul]
  split_ifs with h <;> simp [h]

private theorem cvqcPrivate15_sector_mul_flagProjector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b c : Bool) :
    sourceMemorySector X b * flagProjector M c = if b = c then sourceMemorySector X b else 0 := by
  unfold sourceMemorySector
  rw [Matrix.mul_assoc (flagProjector M b * traceExtracted X), flagProjector_mul]
  split_ifs <;> simp

theorem sourceMemorySector_supported {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b : Bool) :
    flagProjector M b * sourceMemorySector X b * flagProjector M b = sourceMemorySector X b := by
  rw [cvqcPrivate15_flagProjector_mul_sector, if_pos rfl, cvqcPrivate15_sector_mul_flagProjector, if_pos rfl]

/-- Recording a flag sector and tracing out the extracted part preserves total trace when
the two sectors are summed. -/
theorem sourceMemorySector_sum_trace {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    (sourceMemorySector X false + sourceMemorySector X true).trace = X.trace := by
  rw [← traceExtracted_trace X]
  rw [Matrix.trace_add]
  unfold Matrix.trace
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b, m⟩ _
  cases b <;> simp [Matrix.diag_apply, sourceMemorySector, flagProjector, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- Extract one computational-basis component of the first register. -/
def selectData {Q R : Type*} [DecidableEq Q] [DecidableEq R]
    (q : Q) : Matrix R (Q × R) ℂ :=
  Matrix.of fun u p => if p = (q, u) then 1 else 0

private theorem cvqcPrivate15_selectData_mul_conjTranspose {Q R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (q : Q) (X : Matrix (Q × R) (Q × R) ℂ) (u v : R) :
    ((selectData (R := R) q * X * (selectData (R := R) q)ᴴ : Matrix R R ℂ) u v) =
      X (q, u) (q, v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q, v)]
  · simp only [Matrix.conjTranspose_apply, selectData, Matrix.of_apply, if_true, star_one, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (q, u)]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  · intro p _ hp
    simp [Matrix.conjTranspose_apply, selectData, hp]
  · simp

/-- The partial trace has one Kraus operator for each discarded basis component. -/
theorem traceExtracted_kraus {Q R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (X : Matrix (Q × R) (Q × R) ℂ) :
    traceExtracted X = ∑ q : Q, selectData (R := R) q * X * (selectData (R := R) q)ᴴ := by
  ext u v
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply, cvqcPrivate15_selectData_mul_conjTranspose]

theorem flagProjector_conjTranspose {M : Type*} [DecidableEq M] (b : Bool) :
    (flagProjector M b)ᴴ = flagProjector M b := by
  ext ⟨x, m⟩ ⟨y, n⟩
  by_cases h : (x, m) = (y, n)
  · cases h
    by_cases hb : x = b <;> simp [flagProjector, Matrix.conjTranspose_apply, hb]
  · have h' := Ne.symm h
    simp [flagProjector, Matrix.conjTranspose_apply, h, h']

/-- The remaining-memory map of a fixed reference channel has an explicit finite Kraus
representation, independently of the requested preparation and answer label. -/
theorem sourceMemorySector_kraus_of_channel {Q M E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Φ : Superop E (Q × (Bool × M))) (hΦ : IsChannel Φ) (b : Bool) :
    ∃ (m : ℕ) (K : (Q × Fin m) → Matrix (Bool × M) E ℂ),
      ∀ ξ, sourceMemorySector (Φ ξ) b = krausApply K ξ := by
  obtain ⟨m, K, _, hK⟩ := hΦ
  refine ⟨m, fun p => flagProjector M b * selectData (R := Bool × M) p.1 * K p.2, ?_⟩
  intro ξ
  rw [hK, sourceMemorySector, traceExtracted_kraus]
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_mul, flagProjector_conjTranspose, Matrix.mul_assoc]

/-- The two memory sectors of a reference channel jointly preserve the input trace. -/
theorem sourceMemorySector_channel_trace {Q M E : Type*}
    [Fintype Q] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Φ : Superop E (Q × (Bool × M))) (hΦ : IsChannel Φ) (ξ : Matrix E E ℂ) :
    (sourceMemorySector (Φ ξ) false + sourceMemorySector (Φ ξ) true).trace = ξ.trace := by
  rw [sourceMemorySector_sum_trace]
  obtain ⟨m, K, hNorm, hK⟩ := hΦ
  rw [hK, krausApply, Matrix.trace_sum]
  calc
    _ = ∑ k : Fin m, ((K k)ᴴ * K k * ξ).trace := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_mul_comm (K k * ξ), Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hNorm, Matrix.one_mul]

/-- Measurement of one label in the ideal source channel of Section 12. The two supplied
state projectors describe the requested state and its conjugate. Tracing the fixed reference
output and dephasing the flag produce the two memory sectors; each ideal label has the same
factor `1 / card Q`. -/
theorem idealSource_label_branch {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ)
    (A B : Matrix Q Q ℂ) (hA : A * A = A) (hB : B * B = B) :
    let P := A ⊗ₖ flagProjector M false + B ⊗ₖ flagProjector M true
    P * ((1 / (Fintype.card Q : ℂ)) •
      ((1 : Matrix Q Q ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true))) * P =
      (1 / (Fintype.card Q : ℂ)) •
        (A ⊗ₖ sourceMemorySector X false + B ⊗ₖ sourceMemorySector X true) := by
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    cvqcPrivate15_flagProjector_mul_sector, cvqcPrivate15_sector_mul_flagProjector, hA, hB]

/-- Depolarize the extracted data, then dephase the orientation flag. -/
noncomputable def dephaseDepolarizedSource {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ :=
  let mixed := (1 / (Fintype.card Q : ℂ)) • ((1 : Matrix Q Q ℂ) ⊗ₖ traceExtracted X)
  let P₀ := (1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M false
  let P₁ := (1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M true
  P₀ * mixed * P₀ + P₁ * mixed * P₁

private theorem cvqcPrivate15_dephaseDepolarizedSource_eq {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    dephaseDepolarizedSource X = (1 / (Fintype.card Q : ℂ)) •
      ((1 : Matrix Q Q ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true)) := by
  simp only [dephaseDepolarizedSource, sourceMemorySector, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← smul_add, Matrix.kronecker_add]

/-- The labelled ideal preparation applied after a fixed reference channel. -/
noncomputable def idealSource {Q M E : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M]
    (Φ : Superop E (Q × (Bool × M))) (A B : Q → Matrix Q Q ℂ) :
    Superop E (Q × (Q × (Bool × M))) :=
  fun ξ => ∑ v : Q,
    let P := A v ⊗ₖ flagProjector M false + B v ⊗ₖ flagProjector M true
    Matrix.single v v (1 : ℂ) ⊗ₖ (P * dephaseDepolarizedSource (Φ ξ) * P)

/-- Section 12's exact ideal source formula, with the state and its conjugate supplied as
families of projectors. Each memory map depends solely on the fixed reference channel. -/
theorem idealSource_eq {Q M E : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (Φ : Superop E (Q × (Bool × M))) (A B : Q → Matrix Q Q ℂ)
    (hA : ∀ v, A v * A v = A v) (hB : ∀ v, B v * B v = B v) (ξ : Matrix E E ℂ) :
    idealSource Φ A B ξ = (1 / (Fintype.card Q : ℂ)) • ∑ v : Q,
      Matrix.single v v (1 : ℂ) ⊗ₖ
        (A v ⊗ₖ sourceMemorySector (Φ ξ) false + B v ⊗ₖ sourceMemorySector (Φ ξ) true) := by
  simp only [idealSource, cvqcPrivate15_dephaseDepolarizedSource_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [idealSource_label_branch (Φ ξ) (A v) (B v) (hA v) (hB v), Matrix.kronecker_smul]

/-- Each label has the same weight, even when the weights are conditioned on the orientation
flag. The trace on either sector is unchanged apart from the uniform label factor. -/
theorem idealSource_sector_label_trace {Q M : Type*} [Fintype Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ)
    (A : Matrix Q Q ℂ) (hA : A.trace = 1) (b : Bool) :
    ((1 / (Fintype.card Q : ℂ)) • (A ⊗ₖ sourceMemorySector X b)).trace =
      (1 / (Fintype.card Q : ℂ)) * (sourceMemorySector X b).trace := by
  rw [Matrix.trace_smul, Matrix.trace_kronecker, hA, one_mul, smul_eq_mul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PhysicalCrossTerms


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate

private noncomputable def cvqcPrivate16_asFrobeniusVector {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℂ) : EuclideanSpace ℂ (R × C) :=
  WithLp.toLp 2 fun p => A p.1 p.2

private theorem cvqcPrivate16_trace_mul_adjoint_eq_inner {R C : Type*} [Fintype R] [Fintype C]
    (A B : Matrix R C ℂ) : (A * Bᴴ).trace =
      inner ℂ (cvqcPrivate16_asFrobeniusVector B) (cvqcPrivate16_asFrobeniusVector A) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, cvqcPrivate16_asFrobeniusVector]

private theorem cvqcPrivate16_trace_self_adjoint_re {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℂ) : (A * Aᴴ).trace.re = ‖cvqcPrivate16_asFrobeniusVector A‖ ^ 2 := by
  rw [cvqcPrivate16_trace_mul_adjoint_eq_inner, inner_self_eq_norm_sq_to_K]
  change (((‖cvqcPrivate16_asFrobeniusVector A‖ : ℝ) : ℂ) ^ 2).re = _
  simp [pow_two, Complex.mul_re]

private theorem cvqcPrivate16_compress_trace {R C : Type*} [Fintype R] [Fintype C]
    (E : Matrix R R ℂ) (F : Matrix C C ℂ) (A B : Matrix R C ℂ) :
    ((Eᴴ * E) * (A * (Fᴴ * F) * Bᴴ)).trace =
      ((E * A * Fᴴ) * (E * B * Fᴴ)ᴴ).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Eᴴ]
  simp only [Matrix.mul_assoc]

/-- A positive output test of a paired operator term is controlled by the geometric
mean of its two positive counterparts. Both the pre-test state and the effect may
act on an arbitrary joint workspace including retained reference systems. -/
theorem physicalCrossTerm_norm_le {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (A B : Matrix R C ℂ) :
    ‖(M * (A * X * Bᴴ)).trace‖ ≤
      Real.sqrt ((M * (A * X * Aᴴ)).trace.re) * Real.sqrt ((M * (B * X * Bᴴ)).trace.re) := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hE, hF]
  simp only [Matrix.star_eq_conjTranspose, cvqcPrivate16_compress_trace, cvqcPrivate16_trace_self_adjoint_re,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [cvqcPrivate16_trace_mul_adjoint_eq_inner]
  exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

/-- An effect and a positive input give a nonnegative weight on every Kraus branch. -/
theorem physicalCrossTerm_self_nonneg {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (K : Matrix R C ℂ) :
    0 ≤ (M * (K * X * Kᴴ)).trace.re := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hE, hF]
  simp only [Matrix.star_eq_conjTranspose, cvqcPrivate16_compress_trace, cvqcPrivate16_trace_self_adjoint_re]
  positivity

/-- The same physical comparison for an entire paired family with a common Kraus record. -/
theorem physicalCrossFamily_norm_le {I R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (records : Finset I) (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (A B : I → Matrix R C ℂ) :
    ‖∑ i ∈ records, (M * (A i * X * (B i)ᴴ)).trace‖ ≤
      Real.sqrt (∑ i ∈ records, (M * (A i * X * (A i)ᴴ)).trace.re) *
        Real.sqrt (∑ i ∈ records, (M * (B i * X * (B i)ᴴ)).trace.re) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => physicalCrossTerm_norm_le
    M X hM hX (A i) (B i)).trans ?_)
  exact Real.sum_sqrt_mul_sqrt_le records
    (fun i => physicalCrossTerm_self_nonneg M X hM hX (A i))
    (fun i => physicalCrossTerm_self_nonneg M X hM hX (B i))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FactorizableAttack


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate

/-- A single Kraus operator is trace nonincreasing on positive inputs exactly when its
input-side square is bounded by the identity. We use the matrix inequality as the predicate. -/
def IsKrausContraction {A B : Type*} [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) : Prop := Kᴴ * K ≤ 1

theorem IsKrausContraction.mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] (K : Matrix C B ℂ) (L : Matrix B A ℂ)
    (hK : IsKrausContraction K) (hL : IsKrausContraction L) : IsKrausContraction (K * L) := by
  unfold IsKrausContraction at *
  apply Matrix.le_iff.mpr
  have hDiff : (1 : Matrix A A ℂ) - (K * L)ᴴ * (K * L) =
      (1 - Lᴴ * L) + Lᴴ * (1 - Kᴴ * K) * L := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hDiff]
  exact (Matrix.le_iff.mp hL).add ((Matrix.le_iff.mp hK).conjTranspose_mul_mul_same L)

/-- Padding an additional auxiliary register by the identity preserves contraction. -/
theorem IsKrausContraction.kronecker_one {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq R] (K : Matrix B A ℂ) (hK : IsKrausContraction K) :
    IsKrausContraction (K ⊗ₖ (1 : Matrix R R ℂ)) := by
  unfold IsKrausContraction at *
  apply Matrix.le_iff.mpr
  have hDiff : (1 : Matrix (A × R) (A × R) ℂ) -
      (K ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K ⊗ₖ (1 : Matrix R R ℂ)) =
        ((1 : Matrix A A ℂ) - Kᴴ * K) ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.one_kronecker_one]
    ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  rw [hDiff]
  exact (Matrix.le_iff.mp hK).kronecker Matrix.PosSemidef.one

theorem IsKrausContraction.trace_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : Matrix B A ℂ) (hK : IsKrausContraction K)
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) : ((K * ρ * Kᴴ).trace).re ≤ ρ.trace.re := by
  have h := physicalCrossTerm_self_nonneg (1 - Kᴴ * K) ρ (Matrix.le_iff.mp hK) hρ
    (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re] at h
  rw [Matrix.trace_mul_cycle]
  exact sub_nonneg.mp h

/-- Plaintext operators are applied independently within the designated bad support.
The same support can be used across refinements while their local maps vary. -/
def copywisePlaintextOperator {I B : Type*} [Fintype I] [DecidableEq B] [DecidableEq I]
    (S : Finset I) (localOps : I → Matrix B B ℂ) : Matrix (I → B) (I → B) ℂ :=
  Matrix.of fun x y => ∏ i, (if i ∈ S then localOps i else 1) (x i) (y i)

/-- The branch operator of the factorizable attack before the classical key register is
recorded. The order is local plaintext operation, then the pad, then the common outer attack. -/
def factorizableAttackBranch {B R : Type*} [Fintype B] [Fintype R] [DecidableEq R]
    (outer : Matrix (B × R) (B × R) ℂ) (pad plaintext : Matrix B B ℂ) :
    Matrix (B × R) (B × R) ℂ :=
  outer * ((pad * plaintext) ⊗ₖ (1 : Matrix R R ℂ))

theorem factorizableAttackBranch_contraction {B R : Type*} [Fintype B] [Fintype R]
    [DecidableEq B] [DecidableEq R] (outer : Matrix (B × R) (B × R) ℂ) (pad plaintext : Matrix B B ℂ)
    (hOuter : IsKrausContraction outer) (hPad : padᴴ * pad = 1) (hPlain : IsKrausContraction plaintext) :
    IsKrausContraction (factorizableAttackBranch outer pad plaintext) := by
  have hP : IsKrausContraction pad := hPad.le
  have hpadded : IsKrausContraction ((pad * plaintext) ⊗ₖ (1 : Matrix R R ℂ)) :=
    IsKrausContraction.kronecker_one (pad * plaintext)
      (IsKrausContraction.mul pad plaintext hP hPlain)
  exact IsKrausContraction.mul outer _ hOuter hpadded

/-- Reference mass is nonnegative on positive inputs, with zero mass detecting precisely
the operators that vanish on the range of the reference factor. -/
theorem refMass_factor_zero_iff {A B : Type*} [Fintype A] [Fintype B]
    (F : Matrix A A ℂ) (K : Matrix B A ℂ) :
    refMass (Fᴴ * F) K = 0 ↔ K * Fᴴ = 0 := by
  let L := K * Fᴴ
  have h : refMass (Fᴴ * F) K = (L * Lᴴ).trace.re := by
    simp only [refMass, L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hReal : (L * Lᴴ).trace.im = 0 := by
    have hHerm : (L * Lᴴ)ᴴ = L * Lᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hIm := congrArg Complex.im ((Matrix.trace_conjTranspose _).symm.trans (congrArg Matrix.trace hHerm))
    change -(L * Lᴴ).trace.im = (L * Lᴴ).trace.im at hIm
    linarith
  rw [h]
  have hZero : (L * Lᴴ).trace.re = 0 ↔ (L * Lᴴ).trace = 0 := by
    constructor
    · intro hRe
      exact Complex.ext (by simpa using hRe) (by simpa using hReal)
    · intro hTrace
      simp [hTrace]
  exact hZero.trans Matrix.trace_mul_conjTranspose_self_eq_zero_iff

/-- A zero-mass operator makes the cross term vanish on every input supported by the
reference factor. In Section 13 the factor has the fixed auxiliary ket as its range. -/
theorem refMass_zero_cross_left {A B : Type*} [Fintype A] [Fintype B]
    (F X : Matrix A A ℂ) (K L : Matrix B A ℂ) (hK : refMass (Fᴴ * F) K = 0) :
    K * (Fᴴ * X * F) * Lᴴ = 0 := by
  have hz := (refMass_factor_zero_iff F K).mp hK
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

theorem refMass_zero_cross_right {A B : Type*} [Fintype A] [Fintype B]
    (F X : Matrix A A ℂ) (K L : Matrix B A ℂ) (hL : refMass (Fᴴ * F) L = 0) :
    K * (Fᴴ * X * F) * Lᴴ = 0 := by
  have hz : F * Lᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose ((refMass_factor_zero_iff F L).mp hL)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TagEdge


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder MatrixOrder

private abbrev cvqcPrivate18_Tag₂ := Bool × Bool

private def cvqcPrivate18_sign (b : Bool) : ℂ := if b then -1 else 1

/-- Columns, in order, are the unnormalized sum and difference of `00,11`, then of `01,10`.
The two column bits specify the signs of `Z⊗Z` and `X⊗X`, respectively. -/
private def cvqcPrivate18_bellBasis : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ :=
  Matrix.of fun p q => if xor p.1 p.2 = q.1 then cvqcPrivate18_sign (p.1 && q.2) else 0

private noncomputable def cvqcPrivate18_bellDiagonal (a x y z : ℂ) (p : cvqcPrivate18_Tag₂) : ℂ :=
  (a + x * cvqcPrivate18_sign p.2 - y * cvqcPrivate18_sign p.1 * cvqcPrivate18_sign p.2 + z * cvqcPrivate18_sign p.1) / 2

private theorem cvqcPrivate18_from_bell_diagonal (a x y z : ℂ) :
    cvqcPrivate18_bellBasis * Matrix.diagonal (cvqcPrivate18_bellDiagonal a x y z) * cvqcPrivate18_bellBasisᴴ =
      a • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
        y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [cvqcPrivate18_bellBasis, cvqcPrivate18_bellDiagonal, cvqcPrivate18_sign, pauliX, pauliY, pauliZ, Fintype.sum_prod_type,
      Complex.I_mul_I] <;> ring

/-- The edge payoff after averaging over the private one-qubit tags, using the three reported
Bell parities and the two endpoint conjugation flags. A report's `Y` parity is the negative
product of its `X` and `Z` parities. -/
noncomputable def tagEdgePayoff (b c reportX reportZ : Bool) : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ :=
  (47 / 200 : ℂ) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) +
    (cvqcPrivate18_sign reportX / 200) • (pauliX ⊗ₖ pauliX) +
    (-(cvqcPrivate18_sign reportX * cvqcPrivate18_sign reportZ * cvqcPrivate18_sign (b != c)) / 200) • (pauliY ⊗ₖ pauliY) +
    (cvqcPrivate18_sign reportZ / 200) • (pauliZ ⊗ₖ pauliZ)

private abbrev cvqcPrivate18_TagMatrix := Matrix Bool Bool ℂ

private def cvqcPrivate18_tagAxis (b : Bool) (F G : cvqcPrivate18_TagMatrix) (j : Fin 5) : cvqcPrivate18_TagMatrix :=
  ![pauliX, cvqcPrivate18_sign b • pauliY, pauliZ, F, G] j

def tagReport (reportX reportZ : Bool) (j : Fin 5) : Bool :=
  ![reportX, !(xor reportX reportZ), reportZ, false, false] j

private noncomputable def cvqcPrivate18_tagState (A : cvqcPrivate18_TagMatrix) (v : Bool) : cvqcPrivate18_TagMatrix :=
  (1 / 2 : ℂ) • (1 + cvqcPrivate18_sign v • A)

private theorem cvqcPrivate18_tagState_total (A : cvqcPrivate18_TagMatrix) : cvqcPrivate18_tagState A false + cvqcPrivate18_tagState A true = 1 := by
  simp only [cvqcPrivate18_tagState, cvqcPrivate18_sign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul]
  module

private theorem cvqcPrivate18_tag_pair_total (A B : cvqcPrivate18_TagMatrix) :
    (∑ u : Bool, ∑ v : Bool, cvqcPrivate18_tagState A u ⊗ₖ cvqcPrivate18_tagState B v) = 1 := by
  simp only [Fintype.sum_bool, ← Matrix.kronecker_add, ← Matrix.add_kronecker,
    show ∀ C : cvqcPrivate18_TagMatrix, cvqcPrivate18_tagState C true + cvqcPrivate18_tagState C false = 1 from
      fun C => (add_comm _ _).trans (cvqcPrivate18_tagState_total C), Matrix.one_kronecker_one]

private theorem cvqcPrivate18_neg_kronecker (A B : cvqcPrivate18_TagMatrix) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

private theorem cvqcPrivate18_kronecker_neg (A B : cvqcPrivate18_TagMatrix) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

private theorem cvqcPrivate18_tag_pair_parity (A B : cvqcPrivate18_TagMatrix) (p : Bool) :
    (∑ u : Bool, ∑ v : Bool, if xor u v = p then cvqcPrivate18_tagState A u ⊗ₖ cvqcPrivate18_tagState B v else 0) =
      (1 / 2 : ℂ) • (1 + cvqcPrivate18_sign p • (A ⊗ₖ B)) := by
  cases p <;> simp [cvqcPrivate18_tagState, cvqcPrivate18_sign, Matrix.kronecker_add, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.kronecker_smul, cvqcPrivate18_neg_kronecker, cvqcPrivate18_kronecker_neg] <;>
    module

/-- Two independent uniform labels have five choices of basis and two signs each. The first
three axes are the Pauli bases tested by the edge. The other two are unrestricted here because
neither triggers a parity check. -/
noncomputable def tagEdgeAverage (b c reportX reportZ : Bool) (leftF leftG rightF rightG : cvqcPrivate18_TagMatrix) :
    Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ :=
  (1 / 100 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, ∑ u : Bool, ∑ v : Bool,
    if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
      cvqcPrivate18_tagState (cvqcPrivate18_tagAxis b leftF leftG i) u ⊗ₖ cvqcPrivate18_tagState (cvqcPrivate18_tagAxis c rightF rightG j) v else 0

private theorem cvqcPrivate18_tagEdgeAverage_eq_payoff (b c reportX reportZ : Bool)
    (leftF leftG rightF rightG : cvqcPrivate18_TagMatrix) :
    tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG = tagEdgePayoff b c reportX reportZ := by
  unfold tagEdgeAverage
  let A := cvqcPrivate18_tagAxis b leftF leftG
  let B := cvqcPrivate18_tagAxis c rightF rightG
  let missing (i : Fin 5) : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ :=
    if i.val < 3 then 1 - (1 / 2 : ℂ) • (1 + cvqcPrivate18_sign (tagReport reportX reportZ i) • (A i ⊗ₖ B i))
    else 0
  have hPair (i j : Fin 5) :
      (∑ u : Bool, ∑ v : Bool, if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
        cvqcPrivate18_tagState (A i) u ⊗ₖ cvqcPrivate18_tagState (B j) v else 0) = 1 - (if j = i then missing i else 0) := by
    by_cases h : j = i
    · subst j
      by_cases hi : i.val < 3
      · simp only [hi, and_true, true_implies, if_true, cvqcPrivate18_tag_pair_parity, missing, sub_sub_cancel]
      · simp only [hi, and_false, false_implies, if_true, if_false, missing, sub_zero, cvqcPrivate18_tag_pair_total]
    · simp only [h, Ne.symm h, false_and, false_implies, if_true, if_false, sub_zero, cvqcPrivate18_tag_pair_total]
  change (1 / 100 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, ∑ u : Bool, ∑ v : Bool,
    if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
      cvqcPrivate18_tagState (A i) u ⊗ₖ cvqcPrivate18_tagState (B j) v else 0) = _
  simp only [hPair, Finset.sum_sub_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Fin.sum_univ_five]
  have hAxisA : A 0 = pauliX ∧ A 1 = cvqcPrivate18_sign b • pauliY ∧ A 2 = pauliZ := ⟨rfl, rfl, rfl⟩
  have hAxisB : B 0 = pauliX ∧ B 1 = cvqcPrivate18_sign c • pauliY ∧ B 2 = pauliZ := ⟨rfl, rfl, rfl⟩
  have hReport : tagReport reportX reportZ 0 = reportX ∧
      tagReport reportX reportZ 1 = !(xor reportX reportZ) ∧
      tagReport reportX reportZ 2 = reportZ := ⟨rfl, rfl, rfl⟩
  norm_num [missing, Fin.val_natCast, hAxisA.1, hAxisA.2.1, hAxisA.2.2,
    hAxisB.1, hAxisB.2.1, hAxisB.2.2, hReport.1, hReport.2.1, hReport.2.2]
  rw [show (25 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) = (25 : ℂ) • 1 by
    rw [Algebra.smul_def, mul_one, map_ofNat]]
  cases b <;> cases c <;> cases reportX <;> cases reportZ <;>
    simp [tagEdgePayoff, cvqcPrivate18_sign, cvqcPrivate18_neg_kronecker, cvqcPrivate18_kronecker_neg] <;> module

/-- The operator inequality for the explicit payoff in the one-edge tag bound of Section 12.
The payoff is at most `I/4`, and at most `(24/25)I/4` when the flags differ. -/
theorem tagEdgePayoff_le (b c reportX reportZ : Bool) :
    tagEdgePayoff b c reportX reportZ ≤
      (if b = c then (1 / 4 : ℂ) else 24 / 25 / 4) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) := by
  let bound : ℂ := if b = c then 1 / 4 else 24 / 25 / 4
  let x := cvqcPrivate18_sign reportX / 200
  let y := -(cvqcPrivate18_sign reportX * cvqcPrivate18_sign reportZ * cvqcPrivate18_sign (b != c)) / 200
  let z := cvqcPrivate18_sign reportZ / 200
  let d := cvqcPrivate18_bellDiagonal (bound - 47 / 200) (-x) (-y) (-z)
  have hDiag : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    rintro ⟨r, s⟩
    cases b <;> cases c <;> cases reportX <;> cases reportZ <;> cases r <;> cases s <;>
      norm_num [d, bound, x, y, z, cvqcPrivate18_bellDiagonal, cvqcPrivate18_sign, Complex.nonneg_iff,
        Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  apply Matrix.le_iff.mpr
  have hEq : bound • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) - tagEdgePayoff b c reportX reportZ =
      cvqcPrivate18_bellBasis * Matrix.diagonal d * cvqcPrivate18_bellBasisᴴ := by
    rw [show cvqcPrivate18_bellBasis * Matrix.diagonal d * cvqcPrivate18_bellBasisᴴ =
      (bound - 47 / 200) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) + (-x) • (pauliX ⊗ₖ pauliX) +
        (-y) • (pauliY ⊗ₖ pauliY) + (-z) • (pauliZ ⊗ₖ pauliZ) from cvqcPrivate18_from_bell_diagonal ..]
    change bound • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) -
      ((47 / 200 : ℂ) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
        y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ)) = _
    module
  rw [hEq]
  exact hDiag.mul_mul_conjTranspose_same cvqcPrivate18_bellBasis

/-- The one-edge tag bound of Section 12, for the accepted, unnormalized input average. -/
theorem tagEdgeAverage_le (b c reportX reportZ : Bool) (leftF leftG rightF rightG : cvqcPrivate18_TagMatrix) :
    tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG ≤
      (if b = c then (1 / 4 : ℂ) else 24 / 25 / 4) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) := by
  rw [cvqcPrivate18_tagEdgeAverage_eq_payoff]
  exact tagEdgePayoff_le b c reportX reportZ

/-- The average of the accepted tag pairs is positive, as witnessed by its Bell spectrum. -/
theorem tagEdgeAverage_nonneg (b c reportX reportZ : Bool)
    (leftF leftG rightF rightG : cvqcPrivate18_TagMatrix) :
    0 ≤ tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG := by
  rw [cvqcPrivate18_tagEdgeAverage_eq_payoff]
  let x := cvqcPrivate18_sign reportX / 200
  let y := -(cvqcPrivate18_sign reportX * cvqcPrivate18_sign reportZ * cvqcPrivate18_sign (b != c)) / 200
  let z := cvqcPrivate18_sign reportZ / 200
  have hDiag : (Matrix.diagonal (cvqcPrivate18_bellDiagonal (47 / 200) x y z)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    rintro ⟨r, s⟩
    cases b <;> cases c <;> cases reportX <;> cases reportZ <;> cases r <;> cases s <;>
      norm_num [x, y, z, cvqcPrivate18_bellDiagonal, cvqcPrivate18_sign, Complex.nonneg_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
  change 0 ≤ (47 / 200 : ℂ) • (1 : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
    y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ)
  rw [← cvqcPrivate18_from_bell_diagonal]
  exact (hDiag.mul_mul_conjTranspose_same cvqcPrivate18_bellBasis).nonneg

/-- The auxiliary axes of the paper, in the order following X, Y and Z. -/
noncomputable def sourceAxisF : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (pauliY - pauliX)

noncomputable def sourceAxisG : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (pauliY + pauliX)

/-- Conjugation fixes the X/Z labels, flips the Y sign, and exchanges F with G while
flipping their signs. The permutation concerns the private labels alone. -/
def conjugateSourceTagLabel (label : Fin 5 × Bool) : Fin 5 × Bool :=
  ![(0, label.2), (1, !label.2), (2, label.2), (4, !label.2), (3, !label.2)] label.1

theorem conjugateSourceTagLabel_involutive : Function.Involutive conjugateSourceTagLabel := by
  rintro ⟨a, v⟩
  fin_cases a <;> cases v <;> rfl

/-- The same uniform samples supply both orientations after a private relabeling. -/
def sourceTagConjugation : (Fin 5 × Bool) ≃ (Fin 5 × Bool) where
  toFun := conjugateSourceTagLabel
  invFun := conjugateSourceTagLabel
  left_inv := conjugateSourceTagLabel_involutive
  right_inv := conjugateSourceTagLabel_involutive

/-- The one-tag density matrix for the orientation-zero label. -/
noncomputable def sourceTagState (label : Fin 5 × Bool) : Matrix Bool Bool ℂ :=
  cvqcPrivate18_tagState (cvqcPrivate18_tagAxis false sourceAxisF sourceAxisG label.1) label.2

theorem sourceTagState_formula (w : Fin 5) (v : Bool) :
    sourceTagState (w, v) = (1 / 2 : ℂ) • (1 + (if v then (-1 : ℂ) else 1) •
      (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] w)) := by
  fin_cases w <;> simp [sourceTagState, cvqcPrivate18_tagState, cvqcPrivate18_tagAxis, cvqcPrivate18_sign]

theorem sourceTagState_conj (label : Fin 5 × Bool) :
    (sourceTagState label).map star = sourceTagState (sourceTagConjugation label) := by
  rcases label with ⟨a, v⟩
  change (sourceTagState (a, v)).map star = sourceTagState (conjugateSourceTagLabel (a, v))
  ext i j
  fin_cases a <;> cases v <;> cases i <;> cases j <;>
    simp [sourceTagState, conjugateSourceTagLabel, cvqcPrivate18_tagState, cvqcPrivate18_tagAxis, cvqcPrivate18_sign,
      sourceAxisF, sourceAxisG, pauliX, pauliY, pauliZ, Complex.real_smul, map_ofNat] <;> ring

private theorem cvqcPrivate18_sourceAxis_square (i : Fin 5) :
    cvqcPrivate18_tagAxis false sourceAxisF sourceAxisG i * cvqcPrivate18_tagAxis false sourceAxisF sourceAxisG i = 1 := by
  have hX : pauliX * pauliX = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]
  have hY : pauliY * pauliY = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Complex.I_mul_I]
  have hZ : pauliZ * pauliZ = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply]
  have hAnti : pauliY * pauliX = -(pauliX * pauliY) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]
  have hF : (pauliY - pauliX) * (pauliY - pauliX) = (1 : cvqcPrivate18_TagMatrix) + 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hX, hY, hAnti]
    abel
  have hG : (pauliY + pauliX) * (pauliY + pauliX) = (1 : cvqcPrivate18_TagMatrix) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, hX, hY, hAnti]
    abel
  have hScale : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  have hScaleOne : (1 / 2 : ℝ) • ((1 : cvqcPrivate18_TagMatrix) + 1) = 1 := by module
  have hSquare (A : cvqcPrivate18_TagMatrix) (hA : A * A = 1 + 1) :
      ((Real.sqrt 2)⁻¹ : ℝ) • A * (((Real.sqrt 2)⁻¹ : ℝ) • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, hScale, hScaleOne]
  fin_cases i
  · exact hX
  · simpa [cvqcPrivate18_tagAxis, cvqcPrivate18_sign] using hY
  · exact hZ
  · exact hSquare (pauliY - pauliX) hF
  · exact hSquare (pauliY + pauliX) hG

/-- Each source basis is a complete two-outcome projective measurement. -/
theorem sourceTagState_sum (i : Fin 5) : (∑ v : Bool, sourceTagState (i, v)) = 1 := by
  rw [Fintype.sum_bool, add_comm]
  exact cvqcPrivate18_tagState_total _

theorem sourceTagState_mul (i : Fin 5) (v w : Bool) :
    sourceTagState (i, v) * sourceTagState (i, w) = if v = w then sourceTagState (i, v) else 0 := by
  let A := cvqcPrivate18_tagAxis false sourceAxisF sourceAxisG i
  have h := cvqcPrivate18_sourceAxis_square i
  change A * A = (1 : cvqcPrivate18_TagMatrix) at h
  change cvqcPrivate18_tagState A v * cvqcPrivate18_tagState A w = if v = w then cvqcPrivate18_tagState A v else 0
  cases v <;> cases w <;>
    norm_num [cvqcPrivate18_tagState, cvqcPrivate18_sign, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, smul_smul, h] <;>
    module

theorem sourceTagState_hermitian (i : Fin 5) (v : Bool) : (sourceTagState (i, v))ᴴ = sourceTagState (i, v) := by
  ext a b
  fin_cases i <;> cases v <;> cases a <;> cases b <;>
    simp [sourceTagState, cvqcPrivate18_tagState, cvqcPrivate18_sign, cvqcPrivate18_tagAxis, sourceAxisF, sourceAxisG, pauliX, pauliY,
      pauliZ, Matrix.conjTranspose_apply, Complex.real_smul] <;> ring

theorem sourceTagState_trace (i : Fin 5) (v : Bool) : (sourceTagState (i, v)).trace = 1 := by
  fin_cases i <;> cases v <;>
    norm_num [Matrix.trace, Matrix.diag_apply, sourceTagState, cvqcPrivate18_tagState, cvqcPrivate18_sign, cvqcPrivate18_tagAxis, sourceAxisF, sourceAxisG,
      pauliX, pauliY, pauliZ]

/-- The physical one-tag input before the private conjugation relabeling. -/
noncomputable def orientedSourceTagState (b : Bool) (label : Fin 5 × Bool) : Matrix Bool Bool ℂ :=
  if b then (sourceTagState label).map star else sourceTagState label

private theorem cvqcPrivate18_orientedSourceTagState_eq_axis (b : Bool) (i : Fin 5) (v : Bool) :
    orientedSourceTagState b (i, v) = cvqcPrivate18_tagState (cvqcPrivate18_tagAxis b
      (if b then sourceAxisF.map star else sourceAxisF)
      (if b then sourceAxisG.map star else sourceAxisG) i) v := by
  ext x y
  cases b <;> fin_cases i <;> cases v <;> cases x <;> cases y <;>
    simp [orientedSourceTagState, sourceTagState, cvqcPrivate18_tagState, cvqcPrivate18_tagAxis, cvqcPrivate18_sign, sourceAxisF, sourceAxisG,
      pauliX, pauliY, pauliZ, Complex.real_smul, map_ofNat] <;> ring

theorem orientedSourceTagState_sum (b : Bool) (i : Fin 5) :
    (∑ v : Bool, orientedSourceTagState b (i, v)) = 1 := by
  simp only [cvqcPrivate18_orientedSourceTagState_eq_axis, Fintype.sum_bool, add_comm (cvqcPrivate18_tagState _ true)]
  exact cvqcPrivate18_tagState_total _

theorem orientedSourceTagState_nonneg (b : Bool) (label : Fin 5 × Bool) :
    0 ≤ orientedSourceTagState b label := by
  have h := sourceTagState_conj label
  cases b
  · change 0 ≤ sourceTagState label
    obtain ⟨i,v⟩ := label
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (sourceTagState (i,v))
    rwa [sourceTagState_hermitian, sourceTagState_mul, if_pos rfl, ← Matrix.nonneg_iff_posSemidef] at hPSD
  · change 0 ≤ (sourceTagState label).map star
    rw [h]
    obtain ⟨i,v⟩ := sourceTagConjugation label
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (sourceTagState (i,v))
    rwa [sourceTagState_hermitian, sourceTagState_mul, if_pos rfl, ← Matrix.nonneg_iff_posSemidef] at hPSD

/-- The payoff as an average over the original private labels, before any conjugation relabeling. -/
theorem tagEdgeAverage_eq_orientedSourceTags (b c reportX reportZ : Bool) :
    (∑ l : Fin 5 × Bool, ∑ r : Fin 5 × Bool,
      if l.1 = r.1 ∧ l.1.val < 3 → xor l.2 r.2 = tagReport reportX reportZ l.1 then
        (1 / 100 : ℂ) • (orientedSourceTagState b l ⊗ₖ orientedSourceTagState c r) else 0) =
      tagEdgeAverage b c reportX reportZ sourceAxisF sourceAxisG sourceAxisF sourceAxisG := by
  rw [cvqcPrivate18_tagEdgeAverage_eq_payoff]
  rw [← cvqcPrivate18_tagEdgeAverage_eq_payoff b c reportX reportZ
    (if b then sourceAxisF.map star else sourceAxisF) (if b then sourceAxisG.map star else sourceAxisG)
    (if c then sourceAxisF.map star else sourceAxisF) (if c then sourceAxisG.map star else sourceAxisG)]
  have hScale (p : Prop) [Decidable p] (X : Matrix cvqcPrivate18_Tag₂ cvqcPrivate18_Tag₂ ℂ) :
      (if p then (1 / 100 : ℂ) • X else 0) = (1 / 100 : ℂ) • (if p then X else 0) := by
    split <;> simp
  simp only [tagEdgeAverage, Fintype.sum_prod_type, cvqcPrivate18_orientedSourceTagState_eq_axis, hScale,
    ← Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

end QSampVerif

end


