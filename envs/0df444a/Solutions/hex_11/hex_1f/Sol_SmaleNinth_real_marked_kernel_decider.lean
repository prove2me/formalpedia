-- Prove2me | solution 1 for SmaleNinth.real_marked_kernel_decider
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:24:23.71638+00:00
-- url     : https://prove2.me/submissions/3d0583b0-301a-41ce-b96d-dda25046942c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_3e.hex_f1.Def_OAILP_Recovery_PairTime
import Definitions.hex_51.hex_b0.Def_OAILP_RAM_CallablePublicDecision
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant
import Definitions.hex_6e.hex_3e.Def_OAILP_RAM_CallableOddCalls
import Definitions.hex_d2.hex_09.Def_OAILP_RAM_RAMPolynomial
import Theorems.hex_20.hex_d0.Thm_OAI_Optimization_LinearProgramming_Recovery_PairBuilder_timePolynomialFor_bound
import Definitions.hex_31.hex_65.Def_OAILP_Recovery_PairAccess
import Theorems.hex_f5.hex_fd.Thm_OAI_Optimization_LinearProgramming_Recovery_kernelPair_spec
import Theorems.hex_52.hex_8d.Thm_SmaleNinth_ordinary_matrix_pair_input
import Theorems.hex_d1.hex_b8.Thm_SmaleNinth_complementary_bases_over_ordered_field
import Theorems.hex_92.hex_8d.Thm_SmaleNinth_real_complementary_marked_decider
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.GCongr

open Matrix Polynomial OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

private theorem polyMono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [eval_eq_sum, eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private theorem timeBound {h n : ℕ} (l : PairBuilder.Layout h n) :
    PairBuilder.time l ≤ PairBuilder.timePolynomial.eval (h+n+l.scratch+l.previous) :=
  PairBuilder.timePolynomialFor_bound PairBuilder.codeReserve PairBuilder.metaBudget h n l.scratch l.previous

theorem solution :
    ∃ (p : RAM.Program) (c e : ℕ), ∀ (h n : ℕ) (hn : 0 < n) (M : Matrix (Fin h) (Fin n) ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound c e (h+n) ∧
        RAM.Trace p (RAM.start [h,n] (encodedGramInput M)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, M *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩) := by
  obtain ⟨p, c, e, accepts⟩ := SmaleNinth.real_complementary_marked_decider
  obtain ⟨prepare, prepClock, fixed, runPrepare⟩ := SmaleNinth.ordinary_matrix_pair_input (K := ℝ)
  letI : prepare.FixedAccess := fixed
  let call := Fragment.stage (.invoke p 2 (Odd.sink (.index 154)))
  let clear := Odd.leaf (.op (.addrConst 153 0))
  let worker := prepare.seq ((PairBuilder.program true).seq (call.seq clear))
  haveI : worker.FixedAccess := by
    unfold worker call clear Odd.leaf Fragment.stage
    infer_instance
  let guard := Odd.cond (.addrLT 153 154)
  let lengthTerm : Tape.AddressTerm 2 := .reg 0 * .reg 1
  let pairClock : Polynomial ℕ := PairBuilder.timePolynomial.comp (256+X+3*X^2)
  let z : Polynomial ℕ := 2*X+2
  let capClock : Polynomial ℕ := Polynomial.C PairBuilder.codeReserve+6000000*z^9+z^2+2*z+4
  let queryClock : Polynomial ℕ := Polynomial.C c*(X+1)^e
  let clock : Polynomial ℕ := prepClock + (pairClock+(19*capClock+225+(2*queryClock+2)+4))
  let C := clock.eval 1
  let E := clock.natDegree
  let publicClock := Boot.publicDecisionTime lengthTerm worker guard C E
  refine ⟨Boot.publicDecision lengthTerm worker guard 1 0 C E, publicClock.eval 1, publicClock.natDegree, ?_⟩
  intro h n hn M
  let P := fun _ : ℝ => True
  let blank := (start [] ([] : List ℝ)).memory
  obtain ⟨caller, layout, prep, regs, table, empty, _, _, scratch⟩ := runPrepare h n M blank
  have zeroFoot : Footprint layout.previous (blank.atPC 0) := by
    rw [empty]
    exact ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨front, back, k, r, F, R, paired, foot, _, ready, _⟩ :=
    SmaleNinth.complementary_bases_over_ordered_field true layout M blank caller regs table zeroFoot
  obtain ⟨indR, indF, ortho, dim, kernel⟩ := kernelPair_spec M F R ready.firstSpan ready.kernelSpan
  subst n
  let xs := encodedGramInput R++encodedGramInput F
  let cap := PairBuilder.capacity h (r+k) layout.previous
  have raw : RawTapes back layout.out 208 cap xs [r,k] := ready.tapes
  obtain ⟨l, tr, limit, trace, bit, halted, agrees⟩ := accepts r k hn R F indR indF ortho
  have small : bit.toNat < 2 := by cases bit <;> decide
  have invoke := Odd.invoke_packed 2 (.index 154) P back [r,k] xs tr small (fun _ => True.intro)
    trace (fun _ _ => True.intro) halted (fun _ => True.intro)
  have scale : r+k ≤ PairBuilder.scale h (r+k) := by unfold PairBuilder.scale; omega
  have floor : 2 ≤ cap := by unfold cap PairBuilder.capacity; omega
  have room : xs.length ≤ cap := by
    have count : xs.length = (r+k)*(r+k) := by simp [xs, encodedGramInput, Nat.add_mul]
    rw [count]
    apply (Nat.mul_le_mul scale scale).trans
    unfold cap PairBuilder.capacity
    rw [pow_two]
    omega
  have run := Fragment.stage_of_run (front.atPC 0) back layout.out 208 (cap-1) cap xs [r,k] raw
    (fun _ => True.intro) (fun _ => True.intro) True.intro foot (by omega) room (by simpa using floor) invoke
  let result := (tr (Fin.last l)).memory
  let middle := back.putIndex 154 bit.toNat
  let after := middle.putIndex 153 0
  let out := Odd.memory result after
  have clearRun : clear.Run P (Odd.memory result middle) 4 out :=
    Odd.leaf_run P result (fun _ => True.intro)
      (Block.Eval.op_addrConst (safe := Memory.AllData P) middle 153 0 (fun _ => True.intro) (fun _ => True.intro))
  have executed := prep.seq (paired.seq (run.seq clearRun))
  have capBound : cap ≤ capClock.eval (h+(r+k)) := by
    simp only [cap, PairBuilder.capacity, PairBuilder.workerTime, PairBuilder.scale, empty, capClock, z,
      eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, zero_add]
    have scale' : h+2*(r+k)+2 ≤ 2*(h+(r+k))+2 := by omega
    gcongr
  have pairBound : PairBuilder.time layout ≤ pairClock.eval (h+(r+k)) := by
    apply (timeBound layout).trans
    simp only [pairClock, eval_comp, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    apply polyMono
    rw [scratch, empty]
    have rowBound : h*(r+k) ≤ (h+(r+k))^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have square : (r+k)*(r+k) ≤ (h+(r+k))^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have queryBound : l ≤ queryClock.eval (h+(r+k)) := by
    simp only [queryClock, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    apply limit.trans
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have time : prepClock.eval (h+(r+k)) + (PairBuilder.time layout + (19*cap+225+(2*l+2)+4)) ≤
      clock.eval (h+(r+k)) := by
    simp only [clock, eval_add, eval_mul, eval_ofNat]
    omega
  have ideal : worker.Run P (Odd.memory blank (start [h,r+k] (encodedGramInput M)).memory)
      (polyBound C E (h+(r+k))) out := executed.mono (time.trans (polynomial_eval_le_polyBound clock _))
  have length : (encodedGramInput M).length = lengthTerm.value (Boot.dimensions h (r+k)) := by
    change (encodedGramInput M).length = h*(r+k)
    simp [encodedGramInput]
  have flag : guard.test out = bit := by
    change (Odd.cond (.addrLT 153 154)).test (Odd.memory result (middle.putIndex 153 0)) = bit
    rw [Odd.cond_test]
    cases bit <;> simp [Cond.test, middle, Memory.putIndex]
  obtain ⟨steps, timeBound, full, all, tag, _, _⟩ := Boot.publicDecision_correct lengthTerm worker guard 1 0 C E
    h (r+k) (encodedGramInput M) P out length (fun _ => True.intro) True.intro ideal
  rw [flag] at tag
  refine ⟨steps, full, timeBound.trans (polynomial_eval_le_polyBound publicClock _), all, bit,
    by cases bit <;> exact tag, agrees.trans ?_⟩
  have mem (v : Fin (r+k) → ℝ) : v ∈ Submodule.span ℝ (Set.range R.row) ↔ M *ᵥ v = 0 := by
    change v ∈ rowSpace R ↔ _
    rw [kernel]
    exact LinearMap.mem_ker
  simp only [mem]

