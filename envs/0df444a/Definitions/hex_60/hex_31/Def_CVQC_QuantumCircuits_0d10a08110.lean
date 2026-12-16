-- Prove2me | Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
-- name    : CVQC_QuantumCircuits_0d10a08110
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:23:58.643344+00:00
-- url     : https://prove2.me/theorems/6031a64e-6f24-53ea-91f6-68bd32287517
-- title:
--   Compiled remote state preparation and native attempt serialization
-- statement:
--   - **Compiled RSP.** Decode a first report using the secret key, fixed plaintext question, and original public packet, in addition to the raw measured report.
--   - **Ticket Precision Emitter.** Compute the ceiling binary logarithm of a unary input by repeated division by two.
--   - **Control Reflection.** Perform the response unitary, apply one controlled phase to a report wire, and uncompute the response. The native gates of the prover itself act unconditionally.
--   - **Round Serializer.** The contiguous register starting at `base`, with its original wire order preserved.
--
--   The corresponding formal source files are [Lem_QSampVerif_CompiledRSP](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledRSP.lean), [Lem_QSampVerif_TicketPrecisionEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketPrecisionEmitter.lean), [Lem_QSampVerif_NativeControlReflection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlReflection.lean), [Lem_QSampVerif_NativeRoundSerializer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRoundSerializer.lean), [Lem_QSampVerif_CompiledRSPExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledRSPExtraction.lean), [Lem_QSampVerif_NativeTemplateStream](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTemplateStream.lean), [Lem_QSampVerif_CompiledRSPRigidity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledRSPRigidity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledRSP.lean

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

import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledRSP


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Decode a first report using the secret key, fixed plaintext question,
and original public packet, in addition to the raw measured report. -/
abbrev RSPFirstDecoder := QFHEScheme → Str → Str → Str → Str → Str

def rspDefaultDecoder : RSPFirstDecoder := fun S sk _ _ raw => S.dec sk raw

/-- The classical question sampler, preparation embedding and acceptance predicate of
the compiled test used in Section 12. The concrete HN game supplies these algorithms. -/
structure RSPQuestionSet where
  testCoins : ℕ
  sampleTest : Qubits testCoins → Str × Str
  preparationQuestion : (Fin 9 → Fin 5) → Str
  accepts : Str → Str → Str → Str → Bool
  decodeFirst : RSPFirstDecoder := rspDefaultDecoder

/-- A test's first message includes a fresh encryption of the first question and the
public evaluation key. The second question is sent in the clear. -/
def RSPQuestionSet.testParty (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek a b : Str) : ClassicalParty where
  coins := fun tr => if tr.isEmpty then S.encCoins κ a.length else 0
  msg := fun tr e => if tr.isEmpty then tup [ek, S.enc κ sk a (List.ofFn e)] else b
  out := fun
    | [(packet, α), (_, γ)] => some [Q.accepts a b (Q.decodeFirst S sk a packet α) γ]
    | _ => none

/-- A preparation ends after the identical first exchange and stores the decoded answer
in the verifier's private record. The second test operation is omitted entirely. -/
def RSPQuestionSet.preparationParty (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek : Str) (W : Fin 9 → Fin 5) : ClassicalParty where
  coins := fun _ => S.encCoins κ (Q.preparationQuestion W).length
  msg := fun _ e => tup [ek, S.enc κ sk (Q.preparationQuestion W) (List.ofFn e)]
  out := fun
    | [(packet, α)] => some (Q.decodeFirst S sk (Q.preparationQuestion W) packet α)
    | _ => none

theorem RSPQuestionSet.test_prepare_first_coins (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek b : Str) (W : Fin 9 → Fin 5) :
    (Q.testParty S κ sk ek (Q.preparationQuestion W) b).coins [] =
      (Q.preparationParty S κ sk ek W).coins [] := rfl

/-- Neither the initial message nor the first response circuit discloses whether a
test will continue or a preparation will retain the post-response memory. -/
theorem RSPQuestionSet.test_prepare_first_msg (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek b : Str) (W : Fin 9 → Fin 5)
    (e : Qubits (S.encCoins κ (Q.preparationQuestion W).length)) :
    (Q.testParty S κ sk ek (Q.preparationQuestion W) b).msg [] e =
      (Q.preparationParty S κ sk ek W).msg [] e := rfl

/-- The complete test score, including fresh independent keys and the coins used to
sample the questions. The incoming prover state may be unnormalized. -/
noncomputable def RSPQuestionSet.testScore {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ Q.testCoins)⁻¹ * ∑ t : Qubits Q.testCoins,
      let (a, b) := Q.sampleTest t
      runFrom (Q.testParty S κ sk ek a b) ⟨n, [first, second]⟩ (some [true]) 0 2 [] ψ

/-- The post-first-response density for a decoded label and a predicate on public
records. A singleton predicate retains a specified evaluation key, ciphertext
question and ciphertext answer. The sum keeps the actual mass of the selected branch. -/
noncomputable def RSPQuestionSet.preparationBranch {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Str)
    (publicFilter : Str → Str → Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let a := Q.preparationQuestion W
  ((2 : ℂ) ^ S.genCoins κ L)⁻¹ • ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℂ) ^ S.encCoins κ a.length)⁻¹ • ∑ e : Qubits (S.encCoins κ a.length),
      let ct := S.enc κ sk a (List.ofFn e)
      let left := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
      ∑ α : Qubits first.outW.length,
        if publicFilter ek ct (List.ofFn α) = true ∧ Q.decodeFirst S sk a (tup [ek, ct]) (List.ofFn α) = v then
          let state := project first.outW α left
          Matrix.vecMulVec state (star state)
        else 0

/-- The actual decoded label distribution when the first exchange is used as a preparation. -/
noncomputable def RSPQuestionSet.preparationOutcome {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Option Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    runFrom (Q.preparationParty S κ sk ek W) ⟨n, [first]⟩ v 0 1 [] ψ

private theorem cvqcPrivate1_uniformAverage_const (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, x = x := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]

private theorem cvqcPrivate1_one_outcome_mass_le (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    runFrom A P z i k tr ψ ≤ bornWeight ψ := by
  have hAll := runFrom_hasSum A P i k tr ψ
  have h := hAll.summable.sum_le_tsum {z} (fun z' _ => runFrom_nonneg A P z' i k tr ψ)
  simpa only [Finset.sum_singleton, hAll.tsum_eq] using h

theorem RSPQuestionSet.testScore_bounds {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) :
    0 ≤ Q.testScore S κ L first second ψ ∧ Q.testScore S κ L first second ψ ≤ bornWeight ψ := by
  unfold RSPQuestionSet.testScore
  constructor
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro g _
    dsimp only
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro t _
    exact runFrom_nonneg _ _ _ _ _ _ _
  · rw [← cvqcPrivate1_uniformAverage_const (S.genCoins κ L) (bornWeight ψ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro g _
    dsimp only
    rw [← cvqcPrivate1_uniformAverage_const Q.testCoins (bornWeight ψ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun _ _ => cvqcPrivate1_one_outcome_mass_le _ _ _ _ _ _ _

theorem RSPQuestionSet.preparationOutcome_hasSum {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) :
    HasSum (Q.preparationOutcome S κ L first ψ W) (bornWeight ψ) := by
  rw [← cvqcPrivate1_uniformAverage_const (S.genCoins κ L) (bornWeight ψ)]
  unfold RSPQuestionSet.preparationOutcome
  exact (hasSum_sum fun _ _ => runFrom_hasSum _ _ _ _ _ _).mul_left _

private theorem cvqcPrivate1_pureDensity_trace {n : ℕ} (ψ : QState n) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = bornWeight ψ := by
  have h := refMass_ket ψ (1 : Matrix (Qubits n) (Qubits n) ℂ)
  simpa only [refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mulVec] using h

private theorem cvqcPrivate1_traceUniformAverage {A : Type*} [Fintype A] (d : ℕ) (X : Qubits d → Matrix A A ℂ) :
    (((2 : ℂ) ^ d)⁻¹ • ∑ e, X e).trace.re = ((2 : ℝ) ^ d)⁻¹ * ∑ e, (X e).trace.re := by
  have hScale : ((2 : ℂ) ^ d)⁻¹ = Complex.ofReal (((2 : ℝ) ^ d)⁻¹) := by push_cast; rfl
  rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hScale, Complex.re_ofReal_mul, Complex.re_sum]

theorem RSPQuestionSet.preparationBranch_trace {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Str) :
    (Q.preparationBranch S κ L first ψ W v (fun _ _ _ => true)).trace.re =
      Q.preparationOutcome S κ L first ψ W (some v) := by
  unfold RSPQuestionSet.preparationBranch RSPQuestionSet.preparationOutcome
  rw [cvqcPrivate1_traceUniformAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  dsimp only
  rw [cvqcPrivate1_traceUniformAverage, runFrom]
  simp only [List.getElem?_cons_zero, runFrom, RSPQuestionSet.preparationParty, List.nil_append, Option.some.injEq]
  congr 1
  simp only [Matrix.trace_sum, Complex.re_sum, true_and]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  split_ifs
  · rw [mul_one]
    exact cvqcPrivate1_pureDensity_trace _
  · rw [mul_zero, Matrix.trace_zero, Complex.zero_re]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketPrecisionEmitter


set_option autoImplicit false

namespace QSampVerif.TicketPrecisionEmitter

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive cvqcPrivate2_Stack where
  | input | scratch | output
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeStack : Fintype cvqcPrivate2_Stack where
  elems := {.input, .scratch, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate2_Label where
  | start | check | divide | restore
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeLabel : Fintype cvqcPrivate2_Label where
  elems := {.start, .check, .divide, .restore}
  complete k := by cases k <;> decide

private def cvqcPrivate2_program : cvqcPrivate2_Label → Stmt cvqcPrivate2_Stack cvqcPrivate2_Label
  | .start => onPop .input (fun _ => jump .check) .halt
  | .check => onPop .input (fun _ => write [(.input, true), (.output, true)] (jump .divide)) .halt
  | .divide => QSampVerif.Steane.UnaryTM2.divide .input 2 [(.scratch, true)] .divide (jump .restore)
  | .restore => sweep .scratch (fun b => [(.input, b)]) .restore (jump .check)

private abbrev cvqcPrivate2_Config := Cfg cvqcPrivate2_Stack cvqcPrivate2_Label
private abbrev cvqcPrivate2_Run (a b : cvqcPrivate2_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate2_program) a (some b) t

private def cvqcPrivate2_store (inp scratch out : ℕ) : Stacks cvqcPrivate2_Stack
  | .input => unary inp
  | .scratch => unary scratch
  | .output => unary out

private def cvqcPrivate2_live (l : cvqcPrivate2_Label) (n out : ℕ) : cvqcPrivate2_Config := cfg l (cvqcPrivate2_store n 0 out)

private def cvqcPrivate2_final (n : ℕ) : cvqcPrivate2_Config := ⟨none, none, cvqcPrivate2_store 0 0 n⟩

private def cvqcPrivate2_halfRun (n out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live .divide n out) (cvqcPrivate2_live .check (n / 2) out) (2 * (n / 2 + 1)) := by
  let S := cvqcPrivate2_store n 0 out
  let T := cvqcPrivate2_store 0 (n / 2) out
  have h := divideExecution cvqcPrivate2_program cvqcPrivate2_Stack.input 2 [(cvqcPrivate2_Stack.scratch, true)] .divide (jump .restore)
    rfl (by decide) (by simp) S
  have hSize : (S .input).length = n := by simp [S, cvqcPrivate2_store, unary]
  rw [hSize, stepAux_jump] at h
  have hStore : deposit (List.replicate (n / 2) [(cvqcPrivate2_Stack.scratch, true)]).flatten
      (Function.update S .input []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, T, cvqcPrivate2_store, unary]
  rw [hStore] at h
  have hR := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.scratch .input .restore (jump .check) rfl (by decide) T
  have hRestore : Function.update (Function.update T .scratch []) cvqcPrivate2_Stack.input
      ((T .scratch).reverse ++ T .input) = cvqcPrivate2_store (n / 2) 0 out := by
    funext k
    cases k <;> simp [T, cvqcPrivate2_store, unary]
  rw [hRestore, stepAux_jump] at hR
  simpa [S, T, cvqcPrivate2_live, cvqcPrivate2_store, unary, two_mul] using thenRun h hR

private def cvqcPrivate2_checkPositiveRun (n out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live .check (n + 1) out) (cvqcPrivate2_live .divide (n + 1) (out + 1)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate2_program .check) none _) = _
  rw [cvqcPrivate2_program, stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate2_Stack.input, true), (cvqcPrivate2_Stack.output, true)] (jump cvqcPrivate2_Label.divide)) (some true)
    (Function.update (cvqcPrivate2_store (n + 1) 0 out) .input (unary n))) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private theorem cvqcPrivate2_clog_step (n : ℕ) (h : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide) (show 1 < n + 1 by omega)]
  congr 2
  omega

private def cvqcPrivate2_checkRun (n out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live .check n out) (cvqcPrivate2_final (out + Nat.clog 2 (n + 1))) (6 * (n + 1)) := by
  cases n with
  | zero =>
    have hStop : cvqcPrivate2_Run (cvqcPrivate2_live .check 0 out) (cvqcPrivate2_final out) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program .check) none _) = _
      rw [cvqcPrivate2_program, stepAux_onPop]
      rfl
    simpa using weaken hStop (show 1 ≤ 6 * (0 + 1) by decide)
  | succ n =>
    have h := thenRun (thenRun (cvqcPrivate2_checkPositiveRun n out) (cvqcPrivate2_halfRun (n + 1) (out + 1)))
      (cvqcPrivate2_checkRun ((n + 1) / 2) (out + 1))
    rw [cvqcPrivate2_clog_step (n + 1) (by omega)]
    have hOut : out + (Nat.clog 2 ((n + 1) / 2 + 1) + 1) =
        out + 1 + Nat.clog 2 ((n + 1) / 2 + 1) := by omega
    rw [hOut]
    exact weaken h (by omega)
termination_by n
decreasing_by omega

private def cvqcPrivate2_logRun (n : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live .start n 0) (cvqcPrivate2_final (Nat.clog 2 n)) (7 * (n + 1)) := by
  cases n with
  | zero =>
    apply weaken (m := 1) _ (by decide)
    apply oneStep
    change some (stepAux (cvqcPrivate2_program .start) none _) = _
    rw [cvqcPrivate2_program, stepAux_onPop]
    rfl
  | succ n =>
    have hStart : cvqcPrivate2_Run (cvqcPrivate2_live .start (n + 1) 0) (cvqcPrivate2_live .check n 0) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program .start) none _) = _
      rw [cvqcPrivate2_program, stepAux_onPop]
      change some (stepAux (jump cvqcPrivate2_Label.check) (some true)
        (Function.update (cvqcPrivate2_store (n + 1) 0 0) .input (unary n))) = _
      rw [stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStart (cvqcPrivate2_checkRun n 0)
    simpa only [Nat.zero_add] using weaken h (show 1 + 6 * (n + 1) ≤ 7 * (n + 1 + 1) by omega)

/-- Compute the ceiling binary logarithm of a unary input by repeated division by two. -/
theorem clogUnary_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary n) = unary (Nat.clog 2 n) := by
  let inp := unary
  let out := fun n : ℕ => unary (Nat.clog 2 n)
  have hClock (n : ℕ) :
      ∃ t ≤ ((inp n).length + 7) ^ 2, ∃ cf : cvqcPrivate2_Config,
        (flip bind (TM2.step cvqcPrivate2_program))^[t + 1] (some (cvqcPrivate2_live .start n 0)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out n := by
    have hLen : (inp n).length = n := by simp [inp, unary]
    have hBound : 7 * (n + 1) ≤ ((inp n).length + 7) ^ 2 := by
      rw [hLen, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (cvqcPrivate2_logRun n) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp n).length + 7) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate2_final (Nat.clog 2 n), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate2_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate2_program .start
    7 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate2_Stack => ([] : Str)) .input (inp n) = cvqcPrivate2_store n 0 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate2_live, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

namespace GateCount

private inductive cvqcPrivate2_Stack where
  | input | output
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeStack : Fintype cvqcPrivate2_Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate2_Label where
  | tag (code : Fin 5) | first (isCnot : Bool) | second
  deriving DecidableEq, Fintype

private def cvqcPrivate2_advance (i : Fin 5) : Fin 5 := i + 1

private def cvqcPrivate2_afterTag (i : Fin 5) : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label := jump (.first (decide (i = 4)))

private def cvqcPrivate2_completeGate : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label := write [(.output, true)] (jump (.tag 0))

private def cvqcPrivate2_afterFirst (isCnot : Bool) : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label :=
  if isCnot then jump .second else cvqcPrivate2_completeGate

private def cvqcPrivate2_program : cvqcPrivate2_Label → Stmt cvqcPrivate2_Stack cvqcPrivate2_Label
  | .tag code => countUnary .input cvqcPrivate2_Label.tag cvqcPrivate2_advance cvqcPrivate2_afterTag (fun _ => .halt) code
  | .first isCnot => scanUnary .input [] (.first isCnot) (cvqcPrivate2_afterFirst isCnot)
  | .second => scanUnary .input [] .second cvqcPrivate2_completeGate

private abbrev cvqcPrivate2_Config := Cfg cvqcPrivate2_Stack cvqcPrivate2_Label
private abbrev cvqcPrivate2_Run (a b : cvqcPrivate2_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate2_program) a (some b) t

private def cvqcPrivate2_store (input : Str) (out : ℕ) : Stacks cvqcPrivate2_Stack
  | .input => input
  | .output => unary out

private def cvqcPrivate2_live (l : cvqcPrivate2_Label) (input : Str) (out : ℕ) : cvqcPrivate2_Config := cfg l (cvqcPrivate2_store input out)

private def cvqcPrivate2_final (out : ℕ) : cvqcPrivate2_Config := ⟨none, none, cvqcPrivate2_store [] out⟩

private theorem cvqcPrivate2_update_input (input rest : Str) (out : ℕ) :
    Function.update (cvqcPrivate2_store input out) .input rest = cvqcPrivate2_store rest out := by
  funext k
  cases k <;> rfl

private def cvqcPrivate2_readTag (tag : Fin 5) (rest : Str) (out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) (encNat tag.val ++ rest) out) (cvqcPrivate2_live (.first (decide (tag = 4))) rest out)
      (tag.val + 1) := by
  let S := cvqcPrivate2_store (encNat tag.val ++ rest) out
  have h := countUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input cvqcPrivate2_Label.tag cvqcPrivate2_advance cvqcPrivate2_afterTag (fun _ => .halt)
    (fun _ => rfl) 0 S tag.val rest (by simp [S, cvqcPrivate2_store, encNat])
  have hTag : cvqcPrivate2_advance^[tag.val] (0 : Fin 5) = tag := by fin_cases tag <;> decide
  rw [hTag, cvqcPrivate2_afterTag, stepAux_jump, cvqcPrivate2_update_input] at h
  exact h

private def cvqcPrivate2_argRun (label : cvqcPrivate2_Label) (done : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label)
    (hProg : cvqcPrivate2_program label = scanUnary .input [] label done) (j out : ℕ) (rest : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_live label (encNat j ++ rest) out) (stepAux done (some false) (cvqcPrivate2_store rest out)) (j + 1) := by
  let S := cvqcPrivate2_store (encNat j ++ rest) out
  have h := scanUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input [] label done hProg (by simp) S j rest
    (by simp [S, cvqcPrivate2_store, encNat])
  simpa [S, cvqcPrivate2_live, cvqcPrivate2_update_input, deposit] using h

private theorem cvqcPrivate2_completeGate_step (rest : Str) (out : ℕ) :
    stepAux (Γ := fun _ : cvqcPrivate2_Stack => Bool) cvqcPrivate2_completeGate (some false) (cvqcPrivate2_store rest out) =
      cvqcPrivate2_live (.tag 0) rest (out + 1) := by
  rw [cvqcPrivate2_completeGate, stepAux_write, stepAux_jump]
  congr 1
  funext k
  cases k <;> rfl

private def cvqcPrivate2_gateRun {n : ℕ} (g : Instr n) (rest : Str) (out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) (encInstr g ++ rest) out) (cvqcPrivate2_live (.tag 0) rest (out + 1))
      (encInstr g).length := by
  have hOne (tag : Fin 5) (hT : tag ≠ 4) (j : ℕ) :
      cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) ((encNat tag.val ++ encNat j) ++ rest) out)
        (cvqcPrivate2_live (.tag 0) rest (out + 1)) (encNat tag.val ++ encNat j).length := by
    have hTag := cvqcPrivate2_readTag tag (encNat j ++ rest) out
    rw [decide_eq_false hT] at hTag
    have hArg := cvqcPrivate2_argRun (.first false) (cvqcPrivate2_afterFirst false) rfl j out rest
    change cvqcPrivate2_Run _ (stepAux cvqcPrivate2_completeGate (some false) (cvqcPrivate2_store rest out)) _ at hArg
    rw [cvqcPrivate2_completeGate_step] at hArg
    simpa [encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      thenRun hTag hArg
  cases g with
  | h j => exact hOne 0 (by decide) j.val
  | s j => exact hOne 1 (by decide) j.val
  | t j => exact hOne 2 (by decide) j.val
  | x j => exact hOne 3 (by decide) j.val
  | cnot j k hNe =>
    have hTag := cvqcPrivate2_readTag 4 (encNat j.val ++ (encNat k.val ++ rest)) out
    have hLeft := cvqcPrivate2_argRun (.first true) (cvqcPrivate2_afterFirst true) rfl j.val out (encNat k.val ++ rest)
    change cvqcPrivate2_Run _ (stepAux (jump .second) (some false) _) _ at hLeft
    rw [stepAux_jump] at hLeft
    have hRight := cvqcPrivate2_argRun .second cvqcPrivate2_completeGate rfl k.val out rest
    rw [cvqcPrivate2_completeGate_step] at hRight
    simpa [encInstr, encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      thenRun (thenRun hTag hLeft) hRight

private def cvqcPrivate2_gatesRun {n : ℕ} (word : List (Instr n)) (out : ℕ) :
    cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) (word.flatMap encInstr) out) (cvqcPrivate2_live (.tag 0) [] (out + word.length))
      (word.flatMap encInstr).length := by
  induction word generalizing out with
  | nil =>
    simpa using (EvalsToInTime.refl (TM2.step cvqcPrivate2_program) (cvqcPrivate2_live (.tag 0) [] out))
  | cons g gs ih =>
    have h := thenRun (cvqcPrivate2_gateRun g (gs.flatMap encInstr) out) (ih (out + 1))
    have hCount : out + 1 + gs.length = out + (gs.length + 1) := by omega
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, hCount] using h

private def cvqcPrivate2_countRun {n : ℕ} (word : List (Instr n)) :
    cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) (word.flatMap encInstr) 0) (cvqcPrivate2_final word.length) ((word.flatMap encInstr).length + 1) := by
  have hStop : cvqcPrivate2_Run (cvqcPrivate2_live (.tag 0) [] word.length) (cvqcPrivate2_final word.length) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate2_program (.tag 0)) none _) = _
    rw [cvqcPrivate2_program, countUnary, stepAux_onPop]
    rfl
  have h := cvqcPrivate2_gatesRun word 0
  simp only [Nat.zero_add] at h
  exact thenRun h hStop

/-- Count instructions in the flattened published gate encoding. -/
theorem countPolytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (Instr n)), f (word.flatMap encInstr) = unary word.length := by
  let I := (n : ℕ) × List (Instr n)
  let inp (p : I) := p.2.flatMap encInstr
  let out (p : I) := unary p.2.length
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 1) ^ 1, ∃ cf : cvqcPrivate2_Config,
        (flip bind (TM2.step cvqcPrivate2_program))^[t + 1] (some (cvqcPrivate2_live (.tag 0) (inp p) 0)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let h := cvqcPrivate2_countRun p.2
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ (inp p).length + 1 := h.steps_le_m
    exact ⟨t, by rw [pow_one]; omega, cvqcPrivate2_final p.2.length, he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate2_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate2_program (.tag 0)
    1 1 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate2_Stack => ([] : Str)) .input (inp p) = cvqcPrivate2_store (inp p) 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate2_live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word => hs ⟨n, word⟩⟩

end GateCount

private theorem cvqcPrivate2_copies_eq_length (k : ℕ) (w : Str) :
    w.flatMap (fun _ => unary k) = unary (k * w.length) := by
  induction w with
  | nil => simp [unary]
  | cons b w ih =>
    simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
    rw [Nat.add_comm (k * w.length)]
    exact (List.replicate_add k (k * w.length) true).symm

private def cvqcPrivate2_mult (k : ℕ) := StringTransducers.rewriteBits [] [] (fun _ => unary k)

private theorem cvqcPrivate2_mult_eq (k n : ℕ) : cvqcPrivate2_mult k (unary n) = unary (k * n) := by
  unfold cvqcPrivate2_mult StringTransducers.rewriteBits
  rw [List.nil_append, List.append_nil, cvqcPrivate2_copies_eq_length]
  simp [unary]

private theorem cvqcPrivate2_securityParameter_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = unary lam := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime 0
  refine ⟨f, hf, fun lam C => ?_⟩
  have hCode : commonInput lam C = tup [] ++ selfDelim (unary lam) ++ tup [C.encode] := rfl
  rw [hCode, hs [] rfl]

/-- Serialize the exact compiler precision from the published common input. The two
ceilings are computed by unary halving, so the machine never constructs `2^bits`. -/
theorem targetTicketBits_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = encNat (targetTicketBits lam C) := by
  obtain ⟨sec, hSec, hSecSpec⟩ := cvqcPrivate2_securityParameter_polytime
  obtain ⟨target, hTarget, hTargetSpec⟩ := UniformTargetCode.inputTarget_polytime
  obtain ⟨flat, hFlat, hFlatSpec⟩ := CircuitCodeParser.flattenCommonInput_polytime
  obtain ⟨count, hCount, hCountSpec⟩ := GateCount.countPolytime
  obtain ⟨clog, hClog, hClogSpec⟩ := clogUnary_polytime
  let size := StringTransducers.rewriteBits [true, true] [] (fun _ => unary 1)
  let succ := fun w : Str => true :: w
  let finish := StringTransducers.rewriteBits [] (unary 14 ++ [false]) (fun b => [b])
  let secPart := cvqcPrivate2_mult 4 ∘ sec
  let sizePart := cvqcPrivate2_mult 4 ∘ (clog ∘ (size ∘ target))
  let gatePart := cvqcPrivate2_mult 2 ∘ (clog ∘ (succ ∘ (count ∘ flat)))
  have hMult (k : ℕ) : PolyTimeComputable (cvqcPrivate2_mult k) := StringTransducers.rewriteBits_polytime _ _ _
  have hSize : PolyTimeComputable size := StringTransducers.rewriteBits_polytime _ _ _
  have hSucc : PolyTimeComputable succ := StringTransducers.prepend_polytime [true]
  have hFinish : PolyTimeComputable finish := StringTransducers.rewriteBits_polytime _ _ _
  have hpSec : PolyTimeComputable secPart := (hMult 4).comp hSec
  have hpSize : PolyTimeComputable sizePart := (hMult 4).comp (hClog.comp (hSize.comp hTarget))
  have hpGate : PolyTimeComputable gatePart := (hMult 2).comp (hClog.comp (hSucc.comp (hCount.comp hFlat)))
  refine ⟨finish ∘ (fun w => secPart w ++ (sizePart w ++ gatePart w)),
    hFinish.comp (hpSec.append (hpSize.append hpGate)), fun lam C => ?_⟩
  have hSizeSpec : size C.encode = unary (C.encode.length + 2) := by
    change unary 2 ++ C.encode.flatMap (fun _ => unary 1) ++ [] = _
    rw [cvqcPrivate2_copies_eq_length, Nat.one_mul, List.append_nil, Nat.add_comm C.encode.length 2]
    exact (List.replicate_add 2 C.encode.length true).symm
  have hSuccSpec : succ (unary C.circ.flatten.length) = unary (C.circ.flatten.length + 1) := rfl
  change finish (cvqcPrivate2_mult 4 (sec (commonInput lam C)) ++ (cvqcPrivate2_mult 4 (clog (size (target (commonInput lam C)))) ++
    cvqcPrivate2_mult 2 (clog (succ (count (flat (commonInput lam C))))))) = _
  rw [hSecSpec lam C, hTargetSpec lam C, hFlatSpec lam C, hSizeSpec, hClogSpec,
    show CircuitCodeParser.flattenCode C.circ = C.circ.flatten.flatMap encInstr from rfl,
    hCountSpec C.n C.circ.flatten, hSuccSpec, hClogSpec, cvqcPrivate2_mult_eq, cvqcPrivate2_mult_eq, cvqcPrivate2_mult_eq]
  change (List.replicate (4 * lam) true ++ (List.replicate (4 * Nat.clog 2 (C.encode.length + 2)) true ++
      List.replicate (2 * Nat.clog 2 (C.circ.flatten.length + 1)) true)).flatMap (fun b => [b]) ++
      (List.replicate 14 true ++ [false]) = List.replicate (targetTicketBits lam C) true ++ [false]
  simp only [List.flatMap_singleton', ← List.append_assoc, ← List.replicate_add]
  congr 2
  unfold targetTicketBits realCompilerTicketBits protocolScale
  omega

/-- The only remaining serialization premise is the real gate word. Its native
backend, target width, readout, and exact precision are all uniform. -/
theorem compiledTargetCode_polytime_ofRealCode
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode :=
  UniformTargetCode.compiledTargetCode_polytime targetTicketBits_polytime hReal

end QSampVerif.TicketPrecisionEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlReflection


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

abbrev afterControl (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩

def controlCons {n : ℕ} (b : Bool) (x : Qubits n) : Qubits (n + 1) :=
  Fin.cons (α := fun _ => Bool) b x

@[simp] private theorem cvqcPrivate3_controlCons_zero {n : ℕ} (b : Bool) (x : Qubits n) : controlCons b x 0 = b :=
  Fin.cons_zero (α := fun _ => Bool) b x

@[simp] private theorem cvqcPrivate3_controlCons_succ {n : ℕ} (b : Bool) (x : Qubits n) (i : Fin n) :
    controlCons b x i.succ = x i := Fin.cons_succ (α := fun _ => Bool) b x i

private theorem cvqcPrivate3_replaceAfterControl {n : ℕ} (b : Bool) (x y : Qubits n) :
    Steane.replaceBits (afterControl n) (controlCons b x) y = controlCons b y := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Steane.replaceBits_outside (afterControl n) _ _ _]
    · simp
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
  · exact Steane.replaceBits_inside (afterControl n) _ _ i

theorem embedAfterControl_fiber {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) (b : Bool) :
    (fun x => runLayered (Steane.embedCircuit (afterControl n) c) ψ (controlCons b x)) =
      runLayered c (fun x => ψ (controlCons b x)) := by
  let x₀ : Qubits n := fun _ => false
  have h := Steane.runEmbedded_fiber (afterControl n) c (controlCons b x₀) ψ
  simpa only [cvqcPrivate3_replaceAfterControl] using h

private theorem cvqcPrivate3_updateAfterControl {n : ℕ} (b d : Bool) (x : Qubits n) (i : Fin n) :
    Function.update (controlCons b x) i.succ d = controlCons b (Function.update x i d) :=
  (Fin.cons_update (α := fun _ => Bool) b _ _ _).symm

private def cvqcPrivate3_controlPhase {n : ℕ} (i : Fin n) : Layered (n + 1) :=
  [[.h i.succ], [.cnot 0 i.succ (Fin.succ_ne_zero i).symm], [.h i.succ]]

private theorem cvqcPrivate3_controlPhase_run {n : ℕ} (i : Fin n) (ψ : QState (n + 1))
    (b : Bool) (x : Qubits n) :
    runLayered (cvqcPrivate3_controlPhase i) ψ (controlCons b x) =
      (if b && x i then (-1 : ℂ) else 1) * ψ (controlCons b x) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
    rw [inv_pow, h, one_div]
  cases b <;> cases hx : x i
  all_goals
    have hkeep : Function.update x i (x i) = x := Function.update_eq_self _ _
    rw [hx] at hkeep
    simp only [cvqcPrivate3_controlPhase, runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply,
      apply1, cnotState, Fintype.sum_bool, cvqcPrivate3_updateAfterControl, cvqcPrivate3_controlCons_succ, cvqcPrivate3_controlCons_zero,
      Function.update_self, Function.update_idem, hMat, Matrix.of_apply, Complex.ofReal_inv, hx,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.xor_true, Bool.xor_false,
      Bool.not_false, Bool.not_true, if_false, if_true, one_mul, hkeep]
    ring_nf
    simp only [hs]
    ring

/-- Perform the response unitary, apply one controlled phase to a report wire, and
uncompute the response. The native gates of the prover itself act unconditionally. -/
def RoundStep.nativeControlledReflection {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n) :
    Layered (n + 1) :=
  Steane.embedCircuit (afterControl n) (s.nativeResponse m) ++ cvqcPrivate3_controlPhase wire ++
    Steane.embedCircuit (afterControl n) (inverseNativeCircuit (s.nativeResponse m))

/-- Reflection obtained by writing a minus sign on the selected physical response wire. -/
noncomputable def RoundStep.nativeWireReflection {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  (s.responseMatrix m)ᴴ *
    Matrix.diagonal (fun x : Qubits n => if x wire then (-1 : ℂ) else 1) * s.responseMatrix m

theorem RoundStep.nativeControlledReflection_run {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n)
    (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered (s.nativeControlledReflection m wire) ψ (controlCons b x) =
      if b then (s.nativeWireReflection m wire *ᵥ fun y => ψ (controlCons b y)) x else ψ (controlCons b x) := by
  let U := s.responseMatrix m
  let v : QState n := fun y => ψ (controlCons b y)
  let before := Steane.embedCircuit (afterControl n) (s.nativeResponse m)
  let middle := runLayered (cvqcPrivate3_controlPhase wire) (runLayered before ψ)
  have hRun (a c : Layered (n + 1)) (φ : QState (n + 1)) :
      runLayered (a ++ c) φ = runLayered c (runLayered a φ) := List.foldl_append
  have hBefore : (fun y => runLayered before ψ (controlCons b y)) = U *ᵥ v := by
    rw [embedAfterControl_fiber, s.nativeResponse_run]
  have hMiddle : (fun y => middle (controlCons b y)) =
      Matrix.diagonal (fun y : Qubits n => if b && y wire then (-1 : ℂ) else 1) *ᵥ (U *ᵥ v) := by
    funext y
    dsimp only [middle]
    rw [cvqcPrivate3_controlPhase_run, Matrix.mulVec_diagonal]
    exact congrArg (fun φ : QState n => _ * φ y) hBefore
  have hFinish := congrFun (embedAfterControl_fiber (inverseNativeCircuit (s.nativeResponse m)) middle b) x
  rw [RoundStep.nativeControlledReflection, hRun, hRun]
  change _ = if b then (s.nativeWireReflection m wire *ᵥ v) x else v x
  rw [hFinish, hMiddle, s.nativeResponse_inverse]
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, if_false, Matrix.diagonal_one,
      Matrix.one_mul, Matrix.mulVec_mulVec, U, s.responseMatrix_unitary, Matrix.one_mulVec]
  · simp only [Bool.true_and, if_true, Matrix.mulVec_mulVec, RoundStep.nativeWireReflection, U,
      Matrix.mul_assoc]

theorem RoundStep.nativeWireReflection_eq_head {n : ℕ} (s : RoundStep n) (m : Str)
    (wire : Fin n) (hWire : s.outW.head? = some wire) :
    s.nativeWireReflection m wire = s.responseSign m (fun r => r.getD 0 false) := by
  let U := s.responseMatrix m
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if x wire then 1 else 0
  have hRead (x : Qubits n) : (List.ofFn (fun j : Fin s.outW.length => x (s.outW.get j))).getD 0 false =
      x wire := by
    cases s with
    | mk inW circ outW =>
      cases outW with
      | nil => simp at hWire
      | cons w ws =>
        have hw : w = wire := by simpa using hWire
        subst w
        simp [List.getD_eq_getElem?_getD]
  have hSign : (Matrix.diagonal fun x : Qubits n => if x wire then (-1 : ℂ) else 1) = 1 - (2 : ℝ) • D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases hx : x wire <;> norm_num [D, hx, Complex.real_smul]
    · simp [D, h, Matrix.one_apply_ne h]
  unfold RoundStep.nativeWireReflection RoundStep.responseSign RoundStep.responseEffect
  simp only [hRead]
  change Uᴴ * (Matrix.diagonal fun x : Qubits n => if x wire then (-1 : ℂ) else 1) * U = 1 - (2 : ℝ) • (Uᴴ * D * U)
  rw [hSign, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, s.responseMatrix_unitary]

theorem controlHadamard_run {n : ℕ} (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered [[.h 0]] ψ (controlCons b x) = ∑ c : Bool, hadamard b c * ψ (controlCons c x) := by
  have hUpdate (c : Bool) : Function.update (controlCons b x) 0 c = controlCons c x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp
  simp only [runLayered, List.foldl_cons, List.foldl_nil, runLayer, Instr.apply, apply1,
    cvqcPrivate3_controlCons_zero, hUpdate]
  congr 1
  funext c
  cases b <;> cases c <;> simp [hMat, hadamard, Complex.ofReal_inv]

/-- Perform the two controlled response reflections in sequence and read the added
wire in the Hadamard basis. The phase checks share the same physical report wire. -/
def RoundStep.nativeCHSHInterference {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    Layered (n + 1) :=
  singletonLayers ([[.h 0]] ++ s.nativeControlledReflection msgF wire ++ s.nativeControlledReflection msgG wire ++ [[.h 0]])

set_option maxHeartbeats 550000 in
/-- The zero-readout branch of the actual native circuit has the exact accepting
Kraus amplitude from the controlled-reflection Hadamard test. -/
theorem RoundStep.nativeCHSHInterference_run {n : ℕ} (s : RoundStep n) (msgF msgG : Str)
    (wire : Fin n) (ψ : QState n) (x : Qubits n) :
    let F := s.nativeWireReflection msgF wire
    let G := s.nativeWireReflection msgG wire
    let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
    runLayered (s.nativeCHSHInterference msgF msgG wire) input (controlCons false x) =
      (((1 / 2 : ℝ) • ((1 : Matrix (Qubits n) (Qubits n) ℂ) + G * F)) *ᵥ ψ) x := by
  let F := s.nativeWireReflection msgF wire
  let G := s.nativeWireReflection msgG wire
  let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
  let H : Layered (n + 1) := [[.h 0]]
  let v₁ := runLayered H input
  let v₂ := runLayered (s.nativeControlledReflection msgF wire) v₁
  let v₃ := runLayered (s.nativeControlledReflection msgG wire) v₂
  have hAppend (u v : Layered (n + 1)) (φ : QState (n + 1)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  have hFirst (b : Bool) : (fun y => v₁ (controlCons b y)) = (Real.sqrt 2 : ℂ)⁻¹ • ψ := by
    funext y
    change runLayered [[.h 0]] input (controlCons b y) = _
    rw [controlHadamard_run]
    cases b <;> simp [input, controlCons, hadamard]
  have hSecond (b : Bool) : (fun y => v₂ (controlCons b y)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (if b then F *ᵥ ψ else ψ) := by
    funext y
    change runLayered (s.nativeControlledReflection msgF wire) v₁ (controlCons b y) = _
    rw [s.nativeControlledReflection_run, hFirst b]
    cases b
    · simpa only [Bool.false_eq_true, if_false] using congrFun (hFirst false) y
    · simp only [F, if_true, Matrix.mulVec_smul]
  have hThird (b : Bool) : (fun y => v₃ (controlCons b y)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (if b then (G * F) *ᵥ ψ else ψ) := by
    funext y
    change runLayered (s.nativeControlledReflection msgG wire) v₂ (controlCons b y) = _
    rw [s.nativeControlledReflection_run, hSecond b]
    cases b
    · simpa only [Bool.false_eq_true, if_false] using congrFun (hSecond false) y
    · simp only [G, if_true, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [inv_pow, h, one_div]
  simp only [RoundStep.nativeCHSHInterference, singletonLayers_run, hAppend]
  change runLayered [[.h 0]] v₃ (controlCons false x) = _
  rw [controlHadamard_run, Fintype.sum_bool, congrFun (hThird false) x, congrFun (hThird true) x]
  simp only [hadamard, Matrix.of_apply, Bool.false_and, Bool.false_eq_true, if_false, if_true,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, ← hs]
  ring

/-- A single native circuit realizes the test effect on the outcome-forgotten
response state. The physical readout is zero on the added control wire. -/
theorem RoundStep.nativeCHSHInterference_weight {n : ℕ} (s : RoundStep n) (msgF msgG : Str)
    (wire : Fin n) (hWire : s.outW.head? = some wire) (ψ : QState n) :
    let F := s.responseSign msgF (fun r => r.getD 0 false)
    let G := s.responseSign msgG (fun r => r.getD 0 false)
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
    let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
    bornWeight (fun x => runLayered (s.nativeCHSHInterference msgF msgG wire) input (controlCons false x)) =
      chshExpect E (Matrix.vecMulVec ψ (star ψ)) := by
  let F := s.responseSign msgF (fun r => r.getD 0 false)
  let G := s.responseSign msgG (fun r => r.getD 0 false)
  let K := (1 / 2 : ℝ) • ((1 : Matrix (Qubits n) (Qubits n) ℂ) + G * F)
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hBranch (x : Qubits n) :
      runLayered (s.nativeCHSHInterference msgF msgG wire)
        (fun y => if y 0 then 0 else ψ (Fin.tail y)) (controlCons false x) = (K *ᵥ ψ) x := by
    simpa only [RoundStep.nativeWireReflection_eq_head _ _ _ hWire, K, F, G] using
      s.nativeCHSHInterference_run msgF msgG wire ψ x
  have hE := compiledCHSH_interference_effect F G (s.responseSign_hermitian _ _) (s.responseSign_hermitian _ _)
    (s.responseSign_square _ _) (s.responseSign_square _ _)
  simp only [hBranch, bornWeight]
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (K * ρ), ← Matrix.mul_assoc]
  change ((Kᴴ * K) * ρ).trace.re = _
  rw [hE]
  rfl

private theorem cvqcPrivate3_numInstr_append {n : ℕ} (c d : Layered n) : numInstr (c ++ d) = numInstr c + numInstr d := by
  simp [numInstr]

private theorem cvqcPrivate3_numInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (Steane.embedCircuit e c) = numInstr c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (l.map (Steane.embedInstr e)).length + numInstr (Steane.embedCircuit e c) = l.length + numInstr c
    rw [List.length_map, ih]

theorem RoundStep.nativeCHSHInterference_layerOk {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    ∀ l ∈ s.nativeCHSHInterference msgF msgG wire, LayerOk l := singletonLayers_layerOk _

theorem RoundStep.nativeCHSHInterference_numInstr_le {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    numInstr (s.nativeCHSHInterference msgF msgG wire) ≤ 16 * (n + numInstr s.circ) + 8 := by
  simp only [RoundStep.nativeCHSHInterference, singletonLayers_numInstr, RoundStep.nativeControlledReflection,
    cvqcPrivate3_numInstr_append, cvqcPrivate3_numInstr_embed]
  have hH : numInstr ([[(Instr.h 0 : Instr (n + 1))]]) = 1 := rfl
  have hCZ : numInstr (cvqcPrivate3_controlPhase wire) = 3 := rfl
  rw [hH, hCZ]
  have hF := s.nativeResponse_numInstr_le msgF
  have hG := s.nativeResponse_numInstr_le msgG
  have hFi := inverseNativeCircuit_numInstr_le (s.nativeResponse msgF)
  have hGi := inverseNativeCircuit_numInstr_le (s.nativeResponse msgG)
  omega

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRoundSerializer


set_option autoImplicit false

namespace QSampVerif.NativeRoundSerializer

open QAlgorithms QAlgorithms.Complexity TicketWordAssembly

/-- The contiguous register starting at `base`, with its original wire order preserved. -/
def wireOffset {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) : Fin n ↪ Fin m where
  toFun i := ⟨base + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem wireOffset_val {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (i : Fin n) :
    (wireOffset base fits i).val = base + i.val := rfl

private theorem cvqcPrivate4_readPair_polytime :
    ∃ left right : Str → Str, PolyTimeComputable left ∧ PolyTimeComputable right ∧
      (∀ a b : Str, left (tup [a, b]) = a ∧ right (tup [a, b]) = b) := by
  obtain ⟨l, hl, hsl⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨r, hr, hsr⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨l, r, hl, hr, fun a b => ?_⟩
  constructor
  · exact hsl [] rfl a (tup [b])
  · simpa [tup] using hsr [a] rfl b []

private theorem cvqcPrivate4_unaryAppend (a b : ℕ) : unary a ++ unary b = unary (a + b) :=
  (List.replicate_add a b true).symm

private theorem cvqcPrivate4_encodeUnaryFields_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ base i : ℕ,
      f (tup [unary base, unary i]) = selfDelim (unary (base + i)) := by
  obtain ⟨left, right, hl, hr, hs⟩ := cvqcPrivate4_readPair_polytime
  refine ⟨selfDelim ∘ (fun w => left w ++ right w), StringTransducers.selfDelim_polytime.comp (hl.append hr),
    fun base i => ?_⟩
  change selfDelim (left (tup [unary base, unary i]) ++ right (tup [unary base, unary i])) = _
  rw [(hs ..).1, (hs ..).2, cvqcPrivate4_unaryAppend]

private theorem cvqcPrivate4_offsetWireValues_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (base : ℕ) (indices : List ℕ),
      f (selfDelim (unary base) ++ tup (indices.map unary)) = tup (indices.map fun i => unary (base + i)) := by
  obtain ⟨pair, hp, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨index, hIndex, hi⟩ := cvqcPrivate4_encodeUnaryFields_polytime
  obtain ⟨emit, he, ht⟩ := StackMachineComposition.TupleMap.map_polytime hIndex
  refine ⟨emit ∘ pair, he.comp hp, fun base indices => ?_⟩
  change emit (pair (selfDelim (unary base) ++ tup (indices.map unary))) = _
  rw [hs, ht]
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change index (tup [unary base, unary i]) ++
      ((rest.map unary).map (fun field => tup [unary base, field])).flatMap index =
        selfDelim (unary (base + i)) ++ tup (rest.map fun j => unary (base + j))
    rw [hi, ih]

/-- Relocate an ordered list of input or output wires on the persistent prover core. -/
theorem offsetWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (wires : List (Fin n)),
      f (selfDelim (unary base) ++ wireList wires) = wireList (wires.map (wireOffset base fits)) := by
  obtain ⟨f, hf, hs⟩ := cvqcPrivate4_offsetWireValues_polytime
  refine ⟨f, hf, fun n m base fits wires => ?_⟩
  have h := hs base (wires.map Fin.val)
  simpa [wireList, List.map_map, Function.comp_def] using h

/-- Emit all wires of a contiguous bank from its unary base and size. -/
theorem bankWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m),
      f (tup [unary base, unary n]) = wireList ((List.finRange n).map (wireOffset base fits)) := by
  obtain ⟨readBase, readSize, hBase, hSize, hs⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨rows, hRows, hr⟩ := TicketRows.rowInputs_polytime
  obtain ⟨readIndex, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨collect, hCollect, hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hIndex)
  obtain ⟨relocate, hRelocate, hRelocateSpec⟩ := cvqcPrivate4_offsetWireValues_polytime
  let inp (w : Str) := selfDelim (readBase w) ++ collect (rows (readSize w))
  have hp : PolyTimeComputable inp := (StringTransducers.selfDelim_polytime.comp hBase).append
    (hCollect.comp (hRows.comp hSize))
  refine ⟨relocate ∘ inp, hRelocate.comp hp, fun n m base fits => ?_⟩
  have hRow (i : ℕ) : readIndex (TicketRows.rowInput n i) = unary i := by
    have hCode : TicketRows.rowInput n i = tup [unary n] ++ selfDelim (unary i) ++ [] := by simp [TicketRows.rowInput, tup]
    rw [hCode, hi [unary n] rfl]
  have hList : collect (rows (unary n)) = tup ((List.range n).map unary) := by
    rw [hr, hc, TicketRows.rowInputs]
    simp [tup, List.flatMap_map, Function.comp_def, hRow]
  change relocate (selfDelim (readBase (tup [unary base, unary n])) ++ collect (rows (readSize (tup [unary base, unary n])))) = _
  rw [(hs ..).1, (hs ..).2, hList, hRelocateSpec]
  unfold wireList
  rw [List.map_map, ← TicketRows.finRange_values n, List.map_map]
  rfl

private def cvqcPrivate4_close := affineField 1 0

private theorem cvqcPrivate4_close_spec (n : ℕ) : cvqcPrivate4_close (unary n) = encNat n := by
  unfold cvqcPrivate4_close
  rw [affineField_spec, Nat.one_mul, Nat.add_zero]

private theorem cvqcPrivate4_optionalWire_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tag : Fin 5) (wire : Str),
      f (encNat tag.val ++ tup [[], [], [], [], wire]) = if tag = 4 then wire else [] := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractFieldWithIndex_polytime 4
  refine ⟨f, hf, fun tag wire => ?_⟩
  fin_cases tag
  · simpa [tup] using hs [] (by decide) [] (tup [[], [], [], wire])
  · simpa [tup] using hs [[]] (by decide) [] (tup [[], [], wire])
  · simpa [tup] using hs [[], []] (by decide) [] (tup [[], wire])
  · simpa [tup] using hs [[], [], []] (by decide) [] (tup [wire])
  · simpa [tup] using hs [[], [], [], []] (by decide) wire []

private theorem cvqcPrivate4_readOperands_polytime :
    ∃ op first second : Str → Str,
      PolyTimeComputable op ∧ PolyTimeComputable first ∧ PolyTimeComputable second ∧
      ∀ opCode i j : ℕ, op (SourceGateRecords.record opCode i j) = unary opCode ∧
        first (SourceGateRecords.record opCode i j) = unary i ∧
        second (SourceGateRecords.record opCode i j) = unary j := by
  obtain ⟨op, hOp, ho⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨first, hFirst, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨second, hSecond, hj⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨op, first, second, hOp, hFirst, hSecond, fun o i j => ?_⟩
  exact ⟨ho [] rfl (unary o) (tup [unary i, unary j]),
    by simpa [SourceGateRecords.record, tup, List.append_assoc] using hi [unary o] rfl (unary i) (tup [unary j]),
    by simpa [SourceGateRecords.record, tup, List.append_assoc] using hj [unary o, unary i] rfl (unary j) []⟩

private theorem cvqcPrivate4_offsetRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (base : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary base, SourceGateRecords.record tag.val i j]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (base + i) ++ (if tag = 4 then encNat (base + j) else []))) := by
  obtain ⟨base, record, hBase, hRecord, hPair⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨op, first, second, hOp, hFirst, hSecond, hOperands⟩ := cvqcPrivate4_readOperands_polytime
  obtain ⟨choose, hChoose, hChosen⟩ := cvqcPrivate4_optionalWire_polytime
  let opField := cvqcPrivate4_close ∘ (op ∘ record)
  let iField := cvqcPrivate4_close ∘ (fun w => base w ++ first (record w))
  let jField := cvqcPrivate4_close ∘ (fun w => base w ++ second (record w))
  let jChoice := (fun w : Str => List.replicate 4 false ++ selfDelim w) ∘ jField
  let jSuffix := choose ∘ (fun w => opField w ++ jChoice w)
  let body (w : Str) := opField w ++ (iField w ++ jSuffix w)
  let decorate (w : Str) := encNat 1 ++ w
  have hClose : PolyTimeComputable cvqcPrivate4_close := affineField_polytime _ _
  have hpOp : PolyTimeComputable opField := hClose.comp (hOp.comp hRecord)
  have hpI : PolyTimeComputable iField := hClose.comp (hBase.append (hFirst.comp hRecord))
  have hpJ : PolyTimeComputable jField := hClose.comp (hBase.append (hSecond.comp hRecord))
  have hAlt : PolyTimeComputable jChoice := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp hpJ)
  have hpSuffix : PolyTimeComputable jSuffix := hChoose.comp (hpOp.append hAlt)
  have hpBody : PolyTimeComputable body := hpOp.append (hpI.append hpSuffix)
  have hpDecorate : PolyTimeComputable decorate := StringTransducers.prepend_polytime _
  refine ⟨decorate ∘ body, hpDecorate.comp hpBody, fun b tag i j => ?_⟩
  let r := SourceGateRecords.record tag.val i j
  let w := tup [unary b, r]
  have hBaseSpec : base w = unary b := (hPair ..).1
  have hRecordSpec : record w = r := (hPair ..).2
  obtain ⟨hTag, hI, hJ⟩ := hOperands tag.val i j
  have hOpcode : opField w = encNat tag.val := by
    change cvqcPrivate4_close (op (record w)) = _
    rw [hRecordSpec, hTag, cvqcPrivate4_close_spec]
  have hLeft : iField w = encNat (b + i) := by
    change cvqcPrivate4_close (base w ++ first (record w)) = _
    rw [hRecordSpec, hBaseSpec, hI, cvqcPrivate4_unaryAppend, cvqcPrivate4_close_spec]
  have hRight : jField w = encNat (b + j) := by
    change cvqcPrivate4_close (base w ++ second (record w)) = _
    rw [hRecordSpec, hBaseSpec, hJ, cvqcPrivate4_unaryAppend, cvqcPrivate4_close_spec]
  have hSuffix : jSuffix w = if tag = 4 then encNat (b + j) else [] := by
    change choose (opField w ++ (List.replicate 4 false ++ selfDelim (jField w))) = _
    rw [hOpcode, hRight]
    simpa [tup, selfDelim, List.append_assoc] using hChosen tag (encNat (b + j))
  change encNat 1 ++ (opField w ++ (iField w ++ jSuffix w)) = _
  rw [hOpcode, hLeft, hSuffix]

private theorem cvqcPrivate4_offsetGateCode {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (g : Instr n)
    (f : Str → Str) (hs : ∀ (b : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary b, SourceGateRecords.record tag.val i j]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (b + i) ++ (if tag = 4 then encNat (b + j) else [])))) :
    f (tup [unary base, SourceGateRecords.gateRecord g]) = encLayer [Steane.embedInstr (wireOffset base fits) g] := by
  cases g with
  | h i => exact hs base 0 i.val 0
  | s i => exact hs base 1 i.val 0
  | t i => exact hs base 2 i.val 0
  | x i => exact hs base 3 i.val 0
  | cnot i j hij =>
    have h := hs base 4 i.val j.val
    simpa [SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc] using h

private theorem cvqcPrivate4_encode_singletons {n : ℕ} (layers : Layered n) :
    encCirc (singletonLayers layers) = encNat layers.flatten.length ++ layers.flatten.flatMap (fun g => encLayer [g]) := by
  simp [encCirc, encStr, singletonLayers, List.flatMap, List.map_map, Function.comp_def]

private theorem cvqcPrivate4_embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  simp [Steane.embedCircuit, List.map_flatten]

private theorem cvqcPrivate4_mapCircuitRecords_polytime {record : Str → Str} (hRecord : PolyTimeComputable record) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (metadata : Str) (layers : Layered n),
        f (tup [metadata, encCirc layers]) = encNat layers.flatten.length ++
          layers.flatten.flatMap (fun g => record (tup [metadata, SourceGateRecords.gateRecord g])) := by
  obtain ⟨readMetadata, readCircuit, hMetadata, hCircuit, hp⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨flatten, hFlatten, hFlatSpec⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨normalize, hNormalize, hNormSpec⟩ := SourceGateRecords.normalizedRecords_polytime
  obtain ⟨counter, hCounter, hCountSpec⟩ := TicketPrecisionEmitter.GateCount.countPolytime
  obtain ⟨pair, hPair, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hRecord
  let flat := flatten ∘ readCircuit
  let count := cvqcPrivate4_close ∘ (counter ∘ flat)
  let input (w : Str) := selfDelim (readMetadata w) ++ normalize (flat w)
  let body := map ∘ (pair ∘ input)
  have hpFlat : PolyTimeComputable flat := hFlatten.comp hCircuit
  have hpCount : PolyTimeComputable count := (affineField_polytime _ _).comp (hCounter.comp hpFlat)
  have hpInput : PolyTimeComputable input := (StringTransducers.selfDelim_polytime.comp hMetadata).append
    (hNormalize.comp hpFlat)
  have hpBody : PolyTimeComputable body := hMap.comp (hPair.comp hpInput)
  refine ⟨fun w => count w ++ body w, hpCount.append hpBody, fun n metadata layers => ?_⟩
  let w := tup [metadata, encCirc layers]
  have hFlat : flat w = layers.flatten.flatMap encInstr := by
    change flatten (readCircuit w) = _
    rw [(hp ..).2, hFlatSpec, CircuitCodeParser.flattenCode]
  have hCount : count w = encNat layers.flatten.length := by
    change cvqcPrivate4_close (counter (flat w)) = _
    rw [hFlat, hCountSpec n, cvqcPrivate4_close_spec]
  have hBody : body w = layers.flatten.flatMap (fun g => record (tup [metadata, SourceGateRecords.gateRecord g])) := by
    change map (pair (selfDelim (readMetadata w) ++ normalize (flat w))) = _
    rw [(hp ..).1, hFlat, hNormSpec n, hs, hm, List.map_map]
    simp only [List.flatMap_map, Function.comp_def]
  change count w ++ body w = _
  rw [hCount, hBody]

/-- Relocate the instructions of any native Clifford+T circuit onto one contiguous bank.
The output uses singleton layers in the original gate order. -/
theorem offsetCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (layers : Layered n),
      f (tup [unary base, encCirc layers]) = encCirc (singletonLayers (Steane.embedCircuit (wireOffset base fits) layers)) := by
  obtain ⟨offset, hOffset, hOffsetSpec⟩ := cvqcPrivate4_offsetRecord_polytime
  obtain ⟨compiler, hCompiler, h⟩ := cvqcPrivate4_mapCircuitRecords_polytime hOffset
  refine ⟨compiler, hCompiler, fun n m base fits c => ?_⟩
  rw [h, cvqcPrivate4_encode_singletons, cvqcPrivate4_embed_flatten, List.length_map, List.flatMap_map]
  simp only [cvqcPrivate4_offsetGateCode base fits _ offset hOffsetSpec]

private theorem cvqcPrivate4_wireLookup_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n),
        f (tup [wireList (List.ofFn e), unary i.val]) = unary (e i).val := by
  obtain ⟨table, index, hTable, hIndex, hPair⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let input (w : Str) := cvqcPrivate4_close (index w) ++ table w
  have hClose : PolyTimeComputable cvqcPrivate4_close := affineField_polytime _ _
  refine ⟨lookup ∘ input, hLookup.comp ((hClose.comp hIndex).append hTable), ?_⟩
  intro n m e i
  let values := List.ofFn (fun j : Fin n => unary (e j).val)
  let w := tup [wireList (List.ofFn e), unary i.val]
  have hLen : values.length = n := List.length_ofFn
  have hi : i.val < values.length := hLen.symm ▸ i.isLt
  have hField : values[i.val] = unary (e i).val := by simp [values, List.getElem_ofFn]
  have hSplit : wireList (List.ofFn e) =
      tup (values.take i.val) ++ selfDelim (unary (e i).val) ++ tup (values.drop (i.val + 1)) := by
    have he : wireList (List.ofFn e) = tup values := by simp [wireList, values, Function.comp_def]
    rw [he, ← List.take_append_drop i.val values, List.drop_eq_getElem_cons hi]
    conv_lhs => rw [hField]
    simp [tup]
  have hBefore : (values.take i.val).length = i.val := List.length_take_of_le hi.le
  change lookup (cvqcPrivate4_close (index w) ++ table w) = _
  rw [(hPair ..).2, cvqcPrivate4_close_spec, (hPair ..).1, hSplit]
  simpa only [hBefore] using hAt (values.take i.val) (unary (e i).val) (tup (values.drop (i.val + 1)))

/-- Rename all operands of a parsed native gate using the supplied wire order,
and emit one singleton layer. -/
private theorem cvqcPrivate4_remapRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (tag : Fin 5) (i j : Fin n),
        f (tup [wireList (List.ofFn e), SourceGateRecords.record tag.val i.val j.val]) =
          encNat 1 ++ (encNat tag.val ++ (encNat (e i).val ++ (if tag = 4 then encNat (e j).val else []))) := by
  obtain ⟨table, record, hTable, hRecord, hPair⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨op, first, second, hOp, hFirst, hSecond, hOperands⟩ := cvqcPrivate4_readOperands_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := cvqcPrivate4_wireLookup_polytime
  obtain ⟨emit, hEmit, hEmitSpec⟩ := cvqcPrivate4_offsetRecord_polytime
  let firstTarget := lookup ∘ (fun w => tup [table w, first (record w)])
  let secondTarget := lookup ∘ (fun w => tup [table w, second (record w)])
  let token (w : Str) := tup [op (record w), firstTarget w] ++ selfDelim (secondTarget w)
  let wrap (w : Str) := selfDelim [] ++ selfDelim w
  have hL : PolyTimeComputable firstTarget := hLookup.comp (hTable.tup2 (hFirst.comp hRecord))
  have hR : PolyTimeComputable secondTarget := hLookup.comp (hTable.tup2 (hSecond.comp hRecord))
  have hToken : PolyTimeComputable token := ((hOp.comp hRecord).tup2 hL).append
    (StringTransducers.selfDelim_polytime.comp hR)
  have hWrap : PolyTimeComputable wrap :=
    (StringTransducers.prepend_polytime _).comp StringTransducers.selfDelim_polytime
  refine ⟨emit ∘ wrap ∘ token, hEmit.comp (hWrap.comp hToken), ?_⟩
  intro n m e tag i j
  let r := SourceGateRecords.record tag.val i.val j.val
  let w := tup [wireList (List.ofFn e), r]
  have hT : table w = wireList (List.ofFn e) := (hPair ..).1
  have hRcd : record w = r := (hPair ..).2
  obtain ⟨hO, hI, hJ⟩ := hOperands tag.val i.val j.val
  have hLeft : firstTarget w = unary (e i).val := by
    change lookup (tup [table w, first (record w)]) = _
    rw [hT, hRcd, hI, hAt e i]
  have hRight : secondTarget w = unary (e j).val := by
    change lookup (tup [table w, second (record w)]) = _
    rw [hT, hRcd, hJ, hAt e j]
  have hTokenSpec : token w = SourceGateRecords.record tag.val (e i).val (e j).val := by
    change tup [op (record w), firstTarget w] ++ selfDelim (secondTarget w) = _
    rw [hRcd, hO, hLeft, hRight]
    simp [SourceGateRecords.record, tup]
  change emit (wrap (token w)) = _
  have hWrapSpec (r : Str) : wrap r = tup [unary 0, r] := by simp [wrap, tup, unary]
  rw [hTokenSpec, hWrapSpec]
  simpa only [Nat.zero_add] using hEmitSpec 0 tag (e i).val (e j).val

private theorem cvqcPrivate4_remapGateCode {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n)
    (f : Str → Str)
    (h : ∀ (tag : Fin 5) (i j : Fin n),
      f (tup [wireList (List.ofFn e), SourceGateRecords.record tag.val i.val j.val]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (e i).val ++ (if tag = 4 then encNat (e j).val else [])))) :
    f (tup [wireList (List.ofFn e), SourceGateRecords.gateRecord g]) = encLayer [Steane.embedInstr e g] := by
  let zeroAt (i : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  cases g with
  | h i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 0 i (zeroAt i)
  | s i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 1 i (zeroAt i)
  | t i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 2 i (zeroAt i)
  | x i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 3 i (zeroAt i)
  | cnot i j hij =>
    simpa [SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc] using h 4 i j

/-- Relocate arbitrary native gate operands using an explicitly ordered wire map.
This allows fixed gate templates to be instantiated on noncontiguous banks. -/
theorem remapCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n),
      f (tup [wireList (List.ofFn e), encCirc c]) = encCirc (singletonLayers (Steane.embedCircuit e c)) := by
  obtain ⟨record, hRecord, hRenamed⟩ := cvqcPrivate4_remapRecord_polytime
  obtain ⟨compiler, hc, hs⟩ := cvqcPrivate4_mapCircuitRecords_polytime hRecord
  refine ⟨compiler, hc, fun {n m} e c => ?_⟩
  rw [hs, cvqcPrivate4_encode_singletons, cvqcPrivate4_embed_flatten, List.length_map, List.flatMap_map]
  simp only [cvqcPrivate4_remapGateCode e _ record (hRenamed e)]

/-- The published three-field encoding of a round step inside a prover description. -/
def roundCode {n : ℕ} (step : RoundStep n) : Str :=
  tup [wireList step.inW, encCirc step.circ, wireList step.outW]

/-- Relocate one round step onto a contiguous bank of the persistent prover register. -/
def relocateStep {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n) : RoundStep m where
  inW := step.inW.map (wireOffset base fits)
  circ := singletonLayers (Steane.embedCircuit (wireOffset base fits) step.circ)
  outW := step.outW.map (wireOffset base fits)

theorem relocateStep_valid {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (hIn : step.inW.Nodup) (hOut : step.outW.Nodup) :
    (relocateStep base fits step).inW.Nodup ∧ (relocateStep base fits step).outW.Nodup ∧
      ∀ layer ∈ (relocateStep base fits step).circ, LayerOk layer := by
  exact ⟨hIn.map (wireOffset base fits).injective, hOut.map (wireOffset base fits).injective, singletonLayers_layerOk _⟩

theorem xmask_embedded {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (i : Fin n) : xmask (wires.map embed) msg (embed i) = xmask wires msg i := by
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, List.get_eq_getElem,
    List.getElem_map, embed.injective.eq_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.val, by rw [← List.length_map embed]; exact j.isLt⟩, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.val, by rw [List.length_map]; exact j.isLt⟩, hj⟩

theorem xmask_outside {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (j : Fin m) (hj : ¬∃ i, embed i = j) : xmask (wires.map embed) msg j = false := by
  have hNot (i : Fin n) : embed i ≠ j := fun he => hj ⟨i, he⟩
  simp [xmask, hNot]

theorem loadX_embedded {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (x : Qubits m) (ψ : QState m) :
    (fun y => loadX (wires.map embed) msg ψ (Steane.replaceBits embed x y)) =
      loadX wires msg (fun y => ψ (Steane.replaceBits embed x y)) := by
  funext y
  unfold loadX
  congr 1
  funext j
  by_cases hj : ∃ i, embed i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside, xmask_embedded]
  · rw [Steane.replaceBits_outside _ _ _ _ hj, xmask_outside _ _ _ _ hj,
      Steane.replaceBits_outside _ _ _ _ hj, Bool.xor_false]

/-- The relocated response acts on one bank and preserves every spectator amplitude fiber. -/
theorem relocateStep_response {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (message : Str) (ψ : QState m) (x : Qubits m) :
    let embed := wireOffset base fits
    let moved := relocateStep base fits step
    runLayered moved.circ (loadX moved.inW (padEnc message) ψ) x =
      runLayered step.circ (loadX step.inW (padEnc message) (fun y => ψ (Steane.replaceBits embed x y)))
        (x ∘ embed) := by
  dsimp only [relocateStep]
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]

/-- A relocated round measures the same ordered report on its bank. -/
theorem relocateStep_readout {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (x : Qubits m) : (relocateStep base fits step).outW.map x = step.outW.map (x ∘ wireOffset base fits) := by
  simp [relocateStep, List.map_map]

private theorem cvqcPrivate4_roundCodeFields_polytime :
    ∃ input circuit output : Str → Str, PolyTimeComputable input ∧ PolyTimeComputable circuit ∧
      PolyTimeComputable output ∧ ∀ (n : ℕ) (step : RoundStep n),
        input (roundCode step) = wireList step.inW ∧ circuit (roundCode step) = encCirc step.circ ∧
          output (roundCode step) = wireList step.outW := by
  obtain ⟨input, hi, hiSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨circuit, hc, hcSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨output, ho, hoSpec⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨input, circuit, output, hi, hc, ho, fun n step => ?_⟩
  exact ⟨hiSpec [] rfl _ (tup [encCirc step.circ, wireList step.outW]),
    by simpa [roundCode, tup, List.append_assoc] using
      hcSpec [wireList step.inW] rfl (encCirc step.circ) (tup [wireList step.outW]),
    by simpa [roundCode, tup, List.append_assoc] using
      hoSpec [wireList step.inW, encCirc step.circ] rfl (wireList step.outW) []⟩

/-- Serialize the relocated input wires, native instructions, and measured wires of one round. -/
theorem offsetRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (step : RoundStep n),
      f (tup [unary base, roundCode step]) = roundCode (relocateStep base fits step) := by
  obtain ⟨readBase, readRound, hBase, hRound, hp⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨readIn, readCirc, readOut, hIn, hCirc, hOut, hf⟩ := cvqcPrivate4_roundCodeFields_polytime
  obtain ⟨wire, hWire, hw⟩ := offsetWireList_polytime
  obtain ⟨native, hNative, hn⟩ := offsetCircuit_polytime
  let baseField := selfDelim ∘ readBase
  let getIn := readIn ∘ readRound
  let getCirc := readCirc ∘ readRound
  let getOut := readOut ∘ readRound
  let input := wire ∘ (fun w => baseField w ++ getIn w)
  let circuit := native ∘ (fun w => tup [readBase w, getCirc w])
  let output := wire ∘ (fun w => baseField w ++ getOut w)
  have hBaseField := StringTransducers.selfDelim_polytime.comp hBase
  have hi : PolyTimeComputable input := hWire.comp (hBaseField.append (hIn.comp hRound))
  have hc : PolyTimeComputable circuit := hNative.comp (hBase.tup2 (hCirc.comp hRound))
  have ho : PolyTimeComputable output := hWire.comp (hBaseField.append (hOut.comp hRound))
  have hPack : PolyTimeComputable (fun w => tup [input w, circuit w, output w]) := by
    have h := (StringTransducers.selfDelim_polytime.comp hi).append
      ((StringTransducers.selfDelim_polytime.comp hc).append (StringTransducers.selfDelim_polytime.comp ho))
    have he : (fun w => selfDelim (input w) ++ (selfDelim (circuit w) ++ selfDelim (output w))) =
        (fun w => tup [input w, circuit w, output w]) := by
      funext w
      simp [tup]
    rw [← he]
    exact h
  refine ⟨fun w => tup [input w, circuit w, output w], hPack, fun n m b fits step => ?_⟩
  let w := tup [unary b, roundCode step]
  have hb : readBase w = unary b := (hp ..).1
  have hr : readRound w = roundCode step := (hp ..).2
  have hInput : input w = wireList (step.inW.map (wireOffset b fits)) := by
    change wire (selfDelim (readBase w) ++ readIn (readRound w)) = _
    rw [hb, hr, (hf n step).1]
    exact hw n m b fits step.inW
  have hCircuit : circuit w = encCirc (singletonLayers (Steane.embedCircuit (wireOffset b fits) step.circ)) := by
    change native (tup [readBase w, readCirc (readRound w)]) = _
    rw [hb, hr, (hf n step).2.1]
    exact hn n m b fits step.circ
  have hOutput : output w = wireList (step.outW.map (wireOffset b fits)) := by
    change wire (selfDelim (readBase w) ++ readOut (readRound w)) = _
    rw [hb, hr, (hf n step).2.2]
    exact hw n m b fits step.outW
  change tup [input w, circuit w, output w] = _
  rw [hInput, hCircuit, hOutput]
  rfl

/-- Relocate measured or incoming wires using the same ordered lookup table as
native instructions. -/
theorem remapWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (wires : List (Fin n)),
      f (tup [wireList (List.ofFn e), wireList wires]) = wireList (wires.map e) := by
  obtain ⟨table, list, hTable, hList, hFields⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨copyHeader, hCopyHeader, hHeader⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := cvqcPrivate4_wireLookup_polytime
  obtain ⟨emit, hEmit, hOutput⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hLookup)
  let input (w : Str) := selfDelim (table w) ++ list w
  have hInput := (StringTransducers.selfDelim_polytime.comp hTable).append hList
  refine ⟨emit ∘ copyHeader ∘ input, hEmit.comp (hCopyHeader.comp hInput), ?_⟩
  intro n m e wires
  let w := tup [wireList (List.ofFn e), wireList wires]
  have hLookupWire (i : Fin n) :
      lookup (tup [wireList (List.ofFn e), unary i.val]) = unary (e i).val :=
    hAt e i
  change emit (copyHeader (selfDelim (table w) ++ list w)) = _
  rw [(hFields ..).1, (hFields ..).2]
  unfold wireList at *
  rw [hHeader, hOutput]
  simp only [List.map_map, List.flatMap_map, Function.comp_def, hLookupWire]
  simp only [tup, List.flatMap_map]

/-- Place a round on wires in a supplied order that may be noncontiguous. -/
def remapStep {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n) : RoundStep m where
  inW := step.inW.map e
  circ := singletonLayers (Steane.embedCircuit e step.circ)
  outW := step.outW.map e

theorem remapRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n),
      f (tup [wireList (List.ofFn e), roundCode step]) = roundCode (remapStep e step) := by
  obtain ⟨table, round, hTable, hRound, hPair⟩ := cvqcPrivate4_readPair_polytime
  obtain ⟨readIn, readCirc, readOut, hIn, hCirc, hOut, hFields⟩ := cvqcPrivate4_roundCodeFields_polytime
  obtain ⟨wire, hWire, hWireSpec⟩ := remapWireList_polytime
  obtain ⟨native, hNative, hNativeSpec⟩ := remapCircuit_polytime
  let input := wire ∘ (fun w => tup [table w, readIn (round w)])
  let body := native ∘ (fun w => tup [table w, readCirc (round w)])
  let output := wire ∘ (fun w => tup [table w, readOut (round w)])
  have hi : PolyTimeComputable input := hWire.comp (hTable.tup2 (hIn.comp hRound))
  have hb : PolyTimeComputable body := hNative.comp (hTable.tup2 (hCirc.comp hRound))
  have ho : PolyTimeComputable output := hWire.comp (hTable.tup2 (hOut.comp hRound))
  refine ⟨fun w => tup [input w, body w] ++ selfDelim (output w),
    (hi.tup2 hb).append (StringTransducers.selfDelim_polytime.comp ho), ?_⟩
  intro n m e step
  let w := tup [wireList (List.ofFn e), roundCode step]
  have hT : table w = wireList (List.ofFn e) := (hPair ..).1
  have hR : round w = roundCode step := (hPair ..).2
  have hInput : input w = wireList (step.inW.map e) := by
    change wire (tup [table w, readIn (round w)]) = _
    rw [hT, hR, (hFields n step).1, hWireSpec]
  have hBody : body w = encCirc (singletonLayers (Steane.embedCircuit e step.circ)) := by
    change native (tup [table w, readCirc (round w)]) = _
    rw [hT, hR, (hFields n step).2.1, hNativeSpec]
  have hOutput : output w = wireList (step.outW.map e) := by
    change wire (tup [table w, readOut (round w)]) = _
    rw [hT, hR, (hFields n step).2.2, hWireSpec]
  change tup [input w, body w] ++ selfDelim (output w) = _
  simp [hInput, hBody, hOutput, roundCode, remapStep, tup]

private theorem cvqcPrivate4_offset_zero {n : ℕ} (c : Layered n) :
    Steane.embedCircuit (wireOffset 0 (show 0 + n ≤ n by simp)) c = c := by
  have he : wireOffset 0 (show 0 + n ≤ n by simp) = Function.Embedding.refl (Fin n) := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  rw [he]
  have hGate : Steane.embedInstr (Function.Embedding.refl (Fin n)) = id := by
    funext g
    cases g <;> rfl
  simp only [Steane.embedCircuit, hGate, List.map_id_fun, List.map_id]

/-- Join any ordered collection of native circuit fragments, preserving the gate order
and producing the published singleton-layer encoding. -/
theorem joinCircuitCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (parts : List (Layered n)),
      f (tup (parts.map encCirc)) = encCirc (singletonLayers parts.flatten) := by
  obtain ⟨flatten, hFlatten, hFlatSpec⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨collect, hCollect, hCollected⟩ := StackMachineComposition.TupleMap.map_polytime hFlatten
  obtain ⟨counter, hCounter, hCountSpec⟩ := TicketPrecisionEmitter.GateCount.countPolytime
  obtain ⟨serialize, hSerialize, hSerial⟩ := offsetCircuit_polytime
  let count := cvqcPrivate4_close ∘ (counter ∘ collect)
  let allLayers (w : Str) := encNat 1 ++ (count w ++ collect w)
  let pack (w : Str) := selfDelim [] ++ selfDelim w
  have hCount : PolyTimeComputable count := (affineField_polytime _ _).comp (hCounter.comp hCollect)
  have hLayers : PolyTimeComputable allLayers := (StringTransducers.prepend_polytime _).comp (hCount.append hCollect)
  have hPack : PolyTimeComputable pack :=
    (StringTransducers.prepend_polytime _).comp StringTransducers.selfDelim_polytime
  refine ⟨serialize ∘ pack ∘ allLayers, hSerialize.comp (hPack.comp hLayers), ?_⟩
  intro n parts
  let w := tup (parts.map encCirc)
  have hFlat : collect w = parts.flatten.flatten.flatMap encInstr := by
    change collect (tup (parts.map encCirc)) = _
    rw [hCollected]
    induction parts with
    | nil => rfl
    | cons layer parts ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.flatten_append,
        List.flatMap_append, hFlatSpec, CircuitCodeParser.flattenCode, ih]
  have hOne : allLayers w = encCirc [parts.flatten.flatten] := by
    change encNat 1 ++ (cvqcPrivate4_close (counter (collect w)) ++ collect w) = _
    rw [hFlat, hCountSpec n, cvqcPrivate4_close_spec]
    simp only [encCirc, encLayer, encStr, List.flatMap, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map]
  have hPackSpec (s : Str) : pack s = tup [unary 0, s] := by simp [pack, tup, unary]
  change serialize (pack (allLayers w)) = _
  rw [hOne, hPackSpec, hSerial n n 0 (by simp), cvqcPrivate4_offset_zero]
  simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- A fixed circuit template equipped with its actual ambient wire placements. -/
structure CircuitTemplate (ambient : ℕ) where
  width : ℕ
  wires : Fin width ↪ Fin ambient
  source : Layered width

def CircuitTemplate.input {ambient : ℕ} (job : CircuitTemplate ambient) : Str :=
  tup [wireList (List.ofFn job.wires), encCirc job.source]

def CircuitTemplate.instantiated {ambient : ℕ} (job : CircuitTemplate ambient) : Layered ambient :=
  Steane.embedCircuit job.wires job.source

/-- Emit a single compiled circuit from an ordered list of fixed templates
with arbitrary injective wire placements. -/
theorem instantiateCircuitTemplates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ambient : ℕ) (jobs : List (CircuitTemplate ambient)),
      f (tup (jobs.map CircuitTemplate.input)) =
        encCirc (singletonLayers (jobs.map CircuitTemplate.instantiated).flatten) := by
  obtain ⟨remap, hRemap, hRenamed⟩ := remapCircuit_polytime
  obtain ⟨tasks, hTasks, hTaskSpec⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hRemap)
  obtain ⟨join, hJoin, hJoined⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ tasks, hJoin.comp hTasks, ?_⟩
  intro ambient jobs
  have hCode : tasks (tup (jobs.map CircuitTemplate.input)) =
      tup ((jobs.map (singletonLayers ∘ CircuitTemplate.instantiated)).map encCirc) := by
    rw [hTaskSpec]
    simp only [List.map_map, List.flatMap_map, Function.comp_def, CircuitTemplate.input, hRenamed,
      CircuitTemplate.instantiated]
    simp only [tup, List.flatMap_map]
  have hSame :
      (jobs.map (singletonLayers ∘ CircuitTemplate.instantiated)).flatten.flatten =
        (jobs.map CircuitTemplate.instantiated).flatten.flatten := by
    clear hCode
    have hFlatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
      simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten
    induction jobs with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, Function.comp_apply, List.flatten_cons, List.flatten_append, hFlatten, ih]
  change join (tasks (tup (jobs.map CircuitTemplate.input))) = _
  rw [hCode, hJoined]
  simp only [singletonLayers, hSame]

/-- A scheduled local round, together with its reserved bank in the ambient register. -/
structure ScheduledRound (ambient : ℕ) where
  width : ℕ
  base : ℕ
  fits : base + width ≤ ambient
  step : RoundStep width

def ScheduledRound.input {ambient : ℕ} (job : ScheduledRound ambient) : Str :=
  tup [unary job.base, roundCode job.step]

def ScheduledRound.relocated {ambient : ℕ} (job : ScheduledRound ambient) : RoundStep ambient :=
  relocateStep job.base job.fits job.step

/-- Relocate every round in a polynomially generated prover schedule, preserving the schedule order. -/
theorem roundSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (jobs : List (ScheduledRound n)),
      f (tup (jobs.map ScheduledRound.input)) = tup (jobs.map (fun job => roundCode job.relocated)) := by
  obtain ⟨relocate, hRelocate, hr⟩ := offsetRoundCode_polytime
  obtain ⟨f, hf, hs⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hRelocate)
  refine ⟨f, hf, fun n jobs => ?_⟩
  rw [hs]
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    change selfDelim (relocate job.input) ++ (jobs.map ScheduledRound.input).flatMap (selfDelim ∘ relocate) =
      selfDelim (roundCode job.relocated) ++ tup (jobs.map (fun j => roundCode j.relocated))
    rw [show relocate job.input = roundCode job.relocated from hr job.width n job.base job.fits job.step, ih]

/-- The published uniform QPT condition follows from a checked schedule generator and
the unary core-width generator. Every scheduled round is serialized by the offset compiler. -/
theorem isQPTProver_of_schedule (width : ℕ → TargetCircuit → ℕ)
    (jobs : (lam : ℕ) → (C : TargetCircuit) → List (ScheduledRound (width lam C)))
    (hWires : ∀ lam C, ∀ job ∈ jobs lam C, job.step.inW.Nodup ∧ job.step.outW.Nodup)
    (hWidth : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = unary (width lam C))
    (hJobs : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((jobs lam C).map ScheduledRound.input)) :
    IsQPTProver (fun lam C => ⟨width lam C, (jobs lam C).map ScheduledRound.relocated⟩) := by
  constructor
  · intro lam C step hStep
    obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hStep
    obtain ⟨hIn, hOut⟩ := hWires lam C job hj
    exact relocateStep_valid job.base job.fits job.step hIn hOut
  · obtain ⟨widthCode, hWidth, hw⟩ := hWidth
    obtain ⟨schedule, hJobs, hj⟩ := hJobs
    obtain ⟨relocate, hRelocate, hr⟩ := roundSchedule_polytime
    let steps := relocate ∘ schedule
    have hSteps : PolyTimeComputable steps := hRelocate.comp hJobs
    refine ⟨fun w => tup [widthCode w, steps w], hWidth.tup2 hSteps, fun lam C => ?_⟩
    change tup [widthCode (commonInput lam C), relocate (schedule (commonInput lam C))] = _
    rw [hw, hj, hr]
    simp [Prover.encode, roundCode, List.map_map, Function.comp_def]

end QSampVerif.NativeRoundSerializer

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledRSPExtraction


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Applying any fixed extraction map to the preparation density gives the sum of its
Born weights on the corresponding physical responses. The verifier's finite coins
and the public transcript filter keep their original weights. -/
theorem RSPQuestionSet.preparationBranch_refMass {n : ℕ} {B : Type*} [Fintype B]
    (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (ψ : QState n)
    (W : Fin 9 → Fin 5) (v : Str) (filter : Str → Str → Str → Bool)
    (E : Matrix B (Qubits n) ℂ) :
    refMass (Q.preparationBranch S κ L first ψ W v filter) E =
      ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let (sk, ek) := S.gen κ L (List.ofFn g)
        let a := Q.preparationQuestion W
        ((2 : ℝ) ^ S.encCoins κ a.length)⁻¹ * ∑ e : Qubits (S.encCoins κ a.length),
          let ct := S.enc κ sk a (List.ofFn e)
          let left := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
          ∑ α : Qubits first.outW.length,
            if filter ek ct (List.ofFn α) = true ∧ Q.decodeFirst S sk a (tup [ek, ct]) (List.ofFn α) = v then
              bornWeight (E *ᵥ project first.outW α left)
            else 0 := by
  have hScale (d : ℕ) : ((2 : ℂ) ^ d)⁻¹ = Complex.ofReal (((2 : ℝ) ^ d)⁻¹) := by
    push_cast
    rfl
  unfold RSPQuestionSet.preparationBranch
  simp only [hScale, refMass_realScale, refMass_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  split_ifs
  · exact refMass_ket _ _
  · simp [refMass]

/-- The successful and unsuccessful parts of the flag-controlled extraction account
for the entire physical density when the extraction map is an isometry. -/
theorem RSPQuestionSet.preparationBranch_extraction_split {n : ℕ} {M : Type*}
    [Fintype M] [DecidableEq M] (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Qubits 9)
    (filter : Str → Str → Str → Bool) (E : Matrix (Qubits 9 × (Bool × M)) (Qubits n) ℂ)
    (hE : Eᴴ * E = 1) :
    let ρ := Q.preparationBranch S κ L first ψ W (List.ofFn v) filter
    let P := sourceExtractionProjector W v M
    refMass ρ (P * E) + refMass ρ ((1 - P) * E) = ρ.trace.re := by
  let ρ := Q.preparationBranch S κ L first ψ W (List.ofFn v) filter
  let P := sourceExtractionProjector W v M
  have hP : Pᴴ = P := sourceExtractionProjector_hermitian W v M
  have hPP : P * P = P := sourceExtractionProjector_idempotent W v M
  have hSucc : Pᴴ * P = P := by rw [hP, hPP]
  have hComp : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have hSquare (A : Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ)
      (hA : Aᴴ * A = A) : (A * E)ᴴ * (A * E) = Eᴴ * A * E := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Eᴴ, hA]
  have hTrace (A : Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ)
      (hA : Aᴴ * A = A) : refMass ρ (A * E) = ((Eᴴ * A * E) * ρ).trace.re := by
    rw [refMass, Matrix.trace_mul_comm ((A * E) * ρ), ← Matrix.mul_assoc, hSquare A hA]
  change refMass ρ (P * E) + refMass ρ ((1 - P) * E) = ρ.trace.re
  rw [hTrace P hSucc, hTrace (1 - P) hComp, ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, ← Matrix.add_mul,
    ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hE, Matrix.one_mul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTemplateStream


set_option autoImplicit false

namespace QSampVerif.NativeTemplateStream

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

/-- Select one string from a fixed finite list using a computed unary index. -/
theorem select_polytime {D : Type} {k n : ℕ} (args : D → Fin k → ℕ)
    (table : Fin n → Str) {index : (Fin k → ℕ) → ℕ}
    (hIndex : HasProgram index) (hBound : ∀ d, index (args d) < n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = table ⟨index (args d), hBound d⟩ := by
  obtain ⟨p, hp, hValue⟩ := hIndex
  obtain ⟨select, hSelect, hAt⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let values := List.ofFn table
  have hJoin : PolyTimeComputable (fun w => p w ++ false :: tup values) := by
    have hConst : StringTransducers.rewriteBits (false :: tup values) [] (fun _ => []) =
        fun _ => false :: tup values := by
      funext w
      simp [StringTransducers.rewriteBits]
    have hRest : PolyTimeComputable (fun _ => false :: tup values) := by
      rw [← hConst]
      exact StringTransducers.rewriteBits_polytime ..
    exact hp.append hRest
  refine ⟨select ∘ (fun w => p w ++ false :: tup values), hSelect.comp hJoin, fun d => ?_⟩
  let a := args d
  have hPos : index a < values.length := by simpa [values] using hBound d
  let before := values.take (index a)
  let tail := values.drop (index a + 1)
  have hLen : before.length = index a := by simp [before, Nat.min_eq_left hPos.le]
  have hSplit : values = before ++ values[index a] :: tail := by
    dsimp [before, tail]
    rw [← List.drop_eq_getElem_cons hPos, List.take_append_drop]
  have hFrame : tup values = tup before ++ selfDelim values[index a] ++ tup tail := by
    conv_lhs => rw [hSplit]
    simp [tup, List.append_assoc]
  change select (p (input a) ++ false :: tup values) = _
  rw [hValue, hFrame]
  rw [← List.singleton_append, ← List.append_assoc]
  change select (encNat (index a) ++ (tup before ++ selfDelim values[index a] ++ tup tail)) = _
  have hs := hAt before values[index a] (tup tail)
  rw [hLen] at hs
  rw [hs]
  simp [values, a]

/-- Each wire in a fixed-width template can be computed by a separate unary
program, while the ambient register can vary with the input. -/
theorem wireList_polytime {D : Type} {k width : ℕ} {ambient : D → ℕ}
    (args : D → Fin k → ℕ) (e : ∀ d, Fin width ↪ Fin (ambient d))
    (value : Fin width → (Fin k → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d j, value j (args d) = (e d j).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = wireList (List.ofFn (e d)) := by
  choose p hp hSpec using hValue
  let fs := List.ofFn p
  refine ⟨fun w => tup (fs.map fun f => f w), tuple_polytime fs ?_, fun d => ?_⟩
  · intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    exact hp j
  · simp [wireList, fs, List.map_ofFn, Function.comp_def, hSpec, he]

/-- Pair a common wire layout with every selected fixed circuit. -/
def jobs {ambient width : ℕ} (e : Fin width ↪ Fin ambient)
    (sources : List (Layered width)) : List (CircuitTemplate ambient) :=
  sources.map fun source => ⟨width, e, source⟩

/-- A row of fixed templates with computed wire placement and finite opcode
choice has an exact polynomial-time program for its framed job records. -/
theorem jobs_polytime {D : Type} {k width n : ℕ} {ambient : D → ℕ}
    (args : D → Fin k → ℕ) (e : ∀ d, Fin width ↪ Fin (ambient d))
    (value : Fin width → (Fin k → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d j, value j (args d) = (e d j).val)
    (table : Fin n → List (Layered width)) {index : (Fin k → ℕ) → ℕ}
    (hIndex : HasProgram index) (hBound : ∀ d, index (args d) < n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = tup ((jobs (e d) (table ⟨index (args d), hBound d⟩)).map CircuitTemplate.input) := by
  obtain ⟨wires, hWires, hWireSpec⟩ := wireList_polytime args e value hValue he
  obtain ⟨select, hSelect, hSelectSpec⟩ := select_polytime args (fun i => tup ((table i).map encCirc)) hIndex hBound
  obtain ⟨pack, hPack, hPackSpec⟩ := TupleSharedHeader.prependHeader_polytime
  refine ⟨pack ∘ (fun w => selfDelim (wires w) ++ select w),
    hPack.comp ((StringTransducers.selfDelim_polytime.comp hWires).append hSelect), fun d => ?_⟩
  change pack (selfDelim (wires (input (args d))) ++ select (input (args d))) = _
  rw [hWireSpec, hSelectSpec, hPackSpec]
  simp [jobs, CircuitTemplate.input, List.map_map, Function.comp_def]

/-- Enumerate a unary number of records carrying one common payload and
their individual indices, then concatenate a certified row program's outputs. -/
theorem indexedRows_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ header n,
      p (tup [header, unary n]) = (List.range n).flatMap (fun i => f (tup [header, unary i])) := by
  obtain ⟨head, hHead, hHeadSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨second, hSecond, hSecondSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  have hh (x y : Str) : head (tup [x, y]) = x := by
    simpa [tup] using hHeadSpec [] rfl x (selfDelim y)
  have hs (x y : Str) : second (tup [x, y]) = y := by
    simpa [tup] using hSecondSpec [x] rfl y []
  let repack := fun x => tup [head x, second (second x)]
  have hRepack : PolyTimeComputable repack := hHead.tup2 (hSecond.comp hSecond)
  obtain ⟨runRows, hRunRows, hRan⟩ := StackMachineComposition.TupleMap.map_polytime (hf.comp hRepack)
  obtain ⟨share, hShare, hShared⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨rows, hRows, hRowsSpec⟩ := TicketRows.rowInputs_polytime
  let prepare := fun x => selfDelim (head x) ++ rows (second x)
  have hPrepare : PolyTimeComputable prepare :=
    (StringTransducers.selfDelim_polytime.comp hHead).append (hRows.comp hSecond)
  refine ⟨runRows ∘ share ∘ prepare, hRunRows.comp (hShare.comp hPrepare), fun header n => ?_⟩
  dsimp only [Function.comp_apply, prepare]
  rw [hh, hs, hRowsSpec, hShared, hRan]
  simp [TicketRows.rowInputs, TicketRows.rowInput, repack, hh, hs, List.flatMap_map, Function.comp_def]

/-- Enumerate one extra coordinate after a fixed-arity tuple of unary
parameters. Each row program receives the flat tuple, including its index. -/
theorem indexedTupleRows_polytime {k : ℕ} {f : Str → Str} (hf : PolyTimeComputable f)
    {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ a,
      p (input a) = (List.range (count a)).flatMap (fun i => f (input (Fin.snoc a i))) := by
  obtain ⟨head, hHead, hHeadSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨tail, hTail, hTailSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  let repack := fun w => head w ++ selfDelim (tail w)
  have hRepack : PolyTimeComputable repack :=
    hHead.append (StringTransducers.selfDelim_polytime.comp hTail)
  have hPack (a : Fin k → ℕ) (i : ℕ) : repack (tup [input a, unary i]) = input (Fin.snoc a i) := by
    have hh : head (tup [input a, unary i]) = input a := by
      simpa [tup] using hHeadSpec [] rfl (input a) (selfDelim (unary i))
    have ht : tail (tup [input a, unary i]) = unary i := by
      simpa [tup] using hTailSpec [input a] rfl (unary i) []
    change head (tup [input a, unary i]) ++ selfDelim (tail (tup [input a, unary i])) = _
    rw [hh, ht]
    simp only [input, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, tup,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  obtain ⟨rows, hRows, hRowsSpec⟩ := indexedRows_polytime (hf.comp hRepack)
  obtain ⟨n, hn, hN⟩ := hCount
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨rows ∘ (fun w => tup [id w, n w]), hRows.comp (hId.tup2 hn), fun a => ?_⟩
  change rows (tup [input a, n (input a)]) = _
  rw [hN, hRowsSpec]
  simp only [Function.comp_apply, hPack]

end QSampVerif.NativeTemplateStream

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledRSPRigidity


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

theorem bornWeight_add_le {A : Type*} [Fintype A] (x y : A → ℂ) :
    bornWeight (x + y) ≤ 2 * bornWeight x + 2 * bornWeight y := by
  simp only [bornWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  change ‖x a + y a‖ ^ 2 ≤ 2 * ‖x a‖ ^ 2 + 2 * ‖y a‖ ^ 2
  calc
    _ ≤ (‖x a‖ + ‖y a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖x a‖ - ‖y a‖)]

theorem bornWeight_add_three_le {A : Type*} [Fintype A] (u v w : A → ℂ) :
    bornWeight (u + v + w) ≤ 4 * (bornWeight u + bornWeight v + bornWeight w) := by
  have h₁ := bornWeight_add_le u v
  have h₂ := bornWeight_add_le (u + v) w
  have hW : 0 ≤ bornWeight w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem bornWeight_isometry {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (E : Matrix B A ℂ) (hE : Eᴴ * E = 1) (ψ : A → ℂ) :
    bornWeight (E *ᵥ ψ) = bornWeight ψ := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  change (∑ b, ‖(E *ᵥ ψ) b‖ ^ 2) = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (E * ρ), ← Matrix.mul_assoc, hE,
    Matrix.one_mul]
  have h := refMass_ket ψ (1 : Matrix A A ℂ)
  simpa only [refMass, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_mulVec, bornWeight] using h

/-- An extracted answer branch fails its virtual check only to the extent that the
reported answer disagrees with the prover's measurement or that measurement fails to
intertwine with the extracted one. This is the branch inequality before (4.59). -/
theorem rspProjection_weight_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Matrix B A ℂ) (hE : Eᴴ * E = 1)
    (U : Matrix A A ℂ) (P : Matrix B B ℂ) (ψ : A → ℂ) :
    bornWeight (((1 - P) * E) *ᵥ ψ) ≤
      2 * bornWeight ((1 - U) *ᵥ ψ) + 2 * bornWeight ((E * U - P * E) *ᵥ ψ) := by
  have hStep : ((1 - P) * E) *ᵥ ψ =
      E *ᵥ ((1 - U) *ᵥ ψ) + (E * U - P * E) *ᵥ ψ := by
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hStep, ← bornWeight_isometry E hE ((1 - U) *ᵥ ψ)]
  exact bornWeight_add_le _ _

/-- Intertwining errors for the unnormalized Fourier observables control the complete
answer projection error. Listed branches carry their physical masses through the
subnormalized response vectors. -/
theorem rspProjection_sum_le_fourier {G I A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Matrix B A ℂ) (hE : Eᴴ * E = 1) (U : G → Matrix A A ℂ) (P : G → Matrix B B ℂ)
    (v : I → G) (ψ : I → A → ℂ) :
    let D (u : G) := E * U u - P u * E
    (∑ i, bornWeight (((1 - P (v i)) * E) *ᵥ ψ i)) ≤
      2 * (∑ i, bornWeight ((1 - U (v i)) *ᵥ ψ i)) +
      2 * ((Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ, ∑ i,
        bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i)) := by
  classical
  let D (u : G) := E * U u - P u * E
  have hFourier (i : I) :
      (∑ u, bornWeight (D u *ᵥ ψ i)) =
        (Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ,
          bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i) := by
    have h := instrumentFourier_parseval D (Matrix.vecMulVec (ψ i) (star (ψ i)))
    simp only [refMass_ket, bornWeight] at h ⊢
    rw [h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  change (∑ i, bornWeight (((1 - P (v i)) * E) *ᵥ ψ i)) ≤
    2 * (∑ i, bornWeight ((1 - U (v i)) *ᵥ ψ i)) +
      2 * ((Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ, ∑ i,
        bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i))
  calc
    _ ≤ ∑ i, (2 * bornWeight ((1 - U (v i)) *ᵥ ψ i) +
          2 * ∑ u, bornWeight (D u *ᵥ ψ i)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (rspProjection_weight_le E hE (U (v i)) (P (v i)) (ψ i)).trans
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.single_le_sum (f := fun u => bornWeight (D u *ᵥ ψ i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (v i))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hFourier]
      rw [Finset.sum_comm (s := Finset.univ (α := I))]

end QSampVerif

end


