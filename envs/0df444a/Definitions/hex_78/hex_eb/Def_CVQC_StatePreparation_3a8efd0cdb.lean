-- Prove2me | Definitions.hex_78.hex_eb.Def_CVQC_StatePreparation_3a8efd0cdb
-- name    : CVQC_StatePreparation_3a8efd0cdb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:50:56.37898+00:00
-- url     : https://prove2.me/theorems/78ebc616-a39c-52d3-abf9-aedd084e1c64
-- title:
--   Polynomial-time rational coin machine for remote state preparation
-- statement:
--   - **RSP Rational Coin Machine.** Compare a fair-coin string to the dyadic truncation of a rational threshold. The running time is polynomial in the unary operands and coin count.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPRationalCoinMachine](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRationalCoinMachine.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRationalCoinMachine.lean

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

import Definitions.hex_a4.hex_08.Def_CVQC_StatePreparation_ac00df6c60
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6



set_option autoImplicit false

namespace QSampVerif.RationalCoinMachine

open QAlgorithms QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

/-- The same streaming comparison on an ordinary string. -/
def compare (d : ℕ) : Str → ℕ → Bool
  | [], _ => false
  | bit :: coins, u =>
    if bit = rationalCoinDigit d u then compare d coins (rationalCoinRemainder d u) else !bit

theorem compare_ofFn (d n : ℕ) (coin : Qubits n) (u : ℕ) :
    compare d (List.ofFn coin) u = rationalCoinCompare d n coin u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, compare, rationalCoinCompare]
    rw [ih]
    rfl

private inductive Stack | input | denominator | remainder | doubled | used | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .denominator, .remainder, .doubled, .used, .output}
  complete k := by cases k <;> decide

private inductive Label
  | readD | readU | double | subtract | restore (digit : Bool) | finish (digit : Bool) | compareBit (digit : Bool)
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.readD, .readU, .double, .subtract, .restore false, .restore true, .finish false, .finish true,
    .compareBit false, .compareBit true}
  complete k := by
    cases k with
    | restore b | finish b | compareBit b => cases b <;> decide
    | _ => decide

private def returnUsed (digit : Bool) : List (Stack × Bool) :=
  if digit then [(.denominator, true)] else [(.denominator, true), (.remainder, true)]

private def emit (bit : Bool) : Stmt Stack Label := write [(.output, bit)] (.load (fun _ => none) .halt)

private def program : Label → Stmt Stack Label
  | .readD => scanUnary .input [(.denominator, true)] .readD (jump .readU)
  | .readU => scanUnary .input [(.remainder, true)] .readU (jump .double)
  | .double => sweep .remainder (fun _ => [(.doubled, true), (.doubled, true)]) .double (jump .subtract)
  | .subtract => onPop .denominator
      (fun _ => onPop .doubled (fun _ => write [(.used, true)] (jump .subtract))
        (write [(.denominator, true)] (jump (.restore false))))
      (jump (.restore true))
  | .restore digit => sweep .used (fun _ => returnUsed digit) (.restore digit) (jump (.finish digit))
  | .finish digit => sweep .doubled (fun _ => [(.remainder, true)]) (.finish digit) (jump (.compareBit digit))
  | .compareBit digit => onPop .input
      (fun bit => if bit = digit then jump .double else emit (!bit)) (emit false)

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (coins : Str) (d u work used : ℕ) (out : Str) : Stacks Stack
  | .input => coins
  | .denominator => unary d
  | .remainder => unary u
  | .doubled => unary work
  | .used => unary used
  | .output => out

private def live (label : Label) (coins : Str) (d u work used : ℕ) : Config :=
  cfg label (store coins d u work used [])

private def done (coins : Str) (d u work used : ℕ) (bit : Bool) : Config :=
  ⟨none, none, store coins d u work used [bit]⟩

private def loadDRun (d u : ℕ) (coins : Str) :
    Run (live .readD (encNat d ++ (encNat u ++ coins)) 0 0 0 0)
      (live .readU (encNat u ++ coins) d 0 0 0) (d + 1) := by
  let s := store (encNat d ++ (encNat u ++ coins)) 0 0 0 0 []
  have he := scanUnaryExecution program Stack.input [(Stack.denominator, true)] .readD (jump .readU)
    rfl (by decide) s d (encNat u ++ coins) (by simp [s, store, encNat])
  rw [stepAux_jump] at he
  have hStore : deposit (List.replicate d [(Stack.denominator, true)]).flatten
      (Function.update s Stack.input (encNat u ++ coins)) = store (encNat u ++ coins) d 0 0 0 [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, store, unary]
  rw [hStore] at he
  exact he

private def loadURun (d u : ℕ) (coins : Str) :
    Run (live .readU (encNat u ++ coins) d 0 0 0) (live .double coins d u 0 0) (u + 1) := by
  let s := store (encNat u ++ coins) d 0 0 0 []
  have he := scanUnaryExecution program Stack.input [(Stack.remainder, true)] .readU (jump .double)
    rfl (by decide) s u coins (by simp [s, store, encNat])
  rw [stepAux_jump] at he
  have hStore : deposit (List.replicate u [(Stack.remainder, true)]).flatten
      (Function.update s Stack.input coins) = store coins d u 0 0 [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, store, unary]
  rw [hStore] at he
  exact he

private theorem flattenDouble (u : ℕ) :
    (List.replicate u [true, true]).flatten = List.replicate (2 * u) true := by
  induction u with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
    rfl

private def doubleRun (coins : Str) (d u : ℕ) :
    Run (live .double coins d u 0 0) (live .subtract coins d 0 (2 * u) 0) (u + 1) := by
  let s := store coins d u 0 0 []
  let letters : Bool → List (Stack × Bool) := fun _ => [(.doubled, true), (.doubled, true)]
  have h := sweepExecution program Stack.remainder letters .double (jump .subtract) rfl
    (by intro b w hw; simp [letters] at hw; rcases hw with rfl | rfl; decide) s
  rw [stepAux_jump] at h
  have hStore : deposit ((s Stack.remainder).flatMap letters) (Function.update s Stack.remainder []) =
      store coins d 0 (2 * u) 0 [] := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, letters, store, unary, List.flatMap_replicate, flattenDouble]
  have hLen : (s Stack.remainder).length + 1 = u + 1 := by simp [s, store, unary]
  rw [hLen, hStore] at h
  exact h

private def onePair (coins : Str) (d work used : ℕ) :
    Run (live .subtract coins (d+1) 0 (work+1) used) (live .subtract coins d 0 work (used+1)) 1 := by
  apply oneStep
  change some (stepAux (program .subtract) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def pairs (coins : Str) (d work used count : ℕ) :
    Run (live .subtract coins (d + count) 0 (work + count) used)
      (live .subtract coins d 0 work (used + count)) count := by
  induction count generalizing used with
  | zero => simp only [Nat.add_zero]; exact EvalsToInTime.refl _ _
  | succ t ih =>
    have h := thenRun (onePair coins (d + t) (work + t) used) (ih (used + 1))
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1] using h

private def highStep (coins : Str) (work used : ℕ) :
    Run (live .subtract coins 0 0 work used) (live (.restore true) coins 0 0 work used) 1 := by
  apply oneStep
  change some (stepAux (program .subtract) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, stepAux_jump, cfg]

private def lowStep (coins : Str) (d used : ℕ) :
    Run (live .subtract coins (d+1) 0 0 used) (live (.restore false) coins (d+1) 0 0 used) 1 := by
  apply oneStep
  change some (stepAux (program .subtract) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def restoreRun (coins : Str) (digit : Bool) (d work used : ℕ) :
    Run (live (.restore digit) coins d 0 work used)
      (live (.finish digit) coins (d+used) (if digit then 0 else used) work 0) (used + 1) := by
  let s := store coins d 0 work used []
  have h := sweepExecution program Stack.used (fun _ => returnUsed digit) (.restore digit)
    (jump (.finish digit)) rfl
    (by intro b w hw; cases digit <;> simp [returnUsed] at hw <;> rcases hw with rfl | rfl <;> decide) s
  rw [stepAux_jump] at h
  have hStore : deposit ((s Stack.used).flatMap (fun _ => returnUsed digit))
      (Function.update s Stack.used []) = store coins (d+used) (if digit then 0 else used) work 0 [] := by
    funext k
    rw [deposit_flatMap_apply]
    cases digit <;> cases k <;> simp [returnUsed, s, store, unary, List.flatMap_replicate,
      Nat.add_comm used d]
  have hLen : (s Stack.used).length + 1 = used + 1 := by simp [s, store, unary]
  rw [hLen, hStore] at h
  exact h

private def finishRun (coins : Str) (digit : Bool) (d u work : ℕ) :
    Run (live (.finish digit) coins d u work 0) (live (.compareBit digit) coins d (u+work) 0 0) (work+1) := by
  let s := store coins d u work 0 []
  have h := sweepExecution program Stack.doubled (fun _ => [(Stack.remainder, true)]) (.finish digit)
    (jump (.compareBit digit)) rfl
    (by intro b w hw; simp at hw; rcases hw with rfl; decide) s
  rw [stepAux_jump] at h
  have hStore : deposit ((s Stack.doubled).flatMap (fun _ => [(Stack.remainder, true)]))
      (Function.update s Stack.doubled []) = store coins d (u+work) 0 0 [] := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, store, unary, List.flatMap_replicate, Nat.add_comm u work]
  have hLen : (s Stack.doubled).length + 1 = work + 1 := by simp [s, store, unary]
  rw [hLen, hStore] at h
  exact h

private def digitRun (coins : Str) (d u : ℕ) (hu : u < d) :
    Run (live .double coins d u 0 0)
      (live (.compareBit (rationalCoinDigit d u)) coins d (rationalCoinRemainder d u) 0 0) (5*d+5) := by
  by_cases h : d ≤ 2 * u
  · let rem := 2*u - d
    have h0 : 2*u = rem + d := (Nat.sub_add_cancel h).symm
    have hPairs : Run (live .subtract coins d 0 (2*u) 0) (live .subtract coins 0 0 rem d) d := by
      simpa only [h0, Nat.zero_add] using pairs coins 0 rem 0 d
    have hRestore : Run (live (.restore true) coins 0 0 rem d)
        (live (.finish true) coins d 0 rem 0) (d+1) := by
      simpa only [Nat.zero_add, if_true] using restoreRun coins true 0 rem d
    have run := thenRun (thenRun (thenRun (thenRun (doubleRun coins d u) hPairs) (highStep coins rem d))
      hRestore) (finishRun coins true d 0 rem)
    have hTime : u + 1 + d + 1 + (d + 1) + (rem + 1) ≤ 5*d+5 := by dsimp [rem]; omega
    simpa only [rationalCoinRemainder, rationalCoinDigit, h, decide_true, if_true, Nat.zero_add, rem] using
      weaken run hTime
  · let left := d - (2*u+1)
    have hd : left + 1 + 2*u = d := by dsimp [left]; omega
    have hPairs : Run (live .subtract coins d 0 (2*u) 0)
        (live .subtract coins (left+1) 0 0 (2*u)) (2*u) := by
      simpa only [hd, Nat.zero_add] using pairs coins (left+1) 0 0 (2*u)
    have hRestore : Run (live (.restore false) coins (left+1) 0 0 (2*u))
        (live (.finish false) coins d (2*u) 0 0) (2*u+1) := by
      simpa only [hd, Bool.false_eq_true, if_false] using restoreRun coins false (left+1) 0 (2*u)
    have run := thenRun (thenRun (thenRun (thenRun (doubleRun coins d u) hPairs) (lowStep coins left (2*u)))
      hRestore) (finishRun coins false d (2*u) 0)
    simp only [rationalCoinRemainder, rationalCoinDigit, h, decide_false, Bool.false_eq_true, if_false]
    exact weaken run (by omega)

private def matchingBit (coins : Str) (d u : ℕ) (digit : Bool) :
    Run (live (.compareBit digit) (digit :: coins) d u 0 0) (live .double coins d u 0 0) 1 := by
  apply oneStep
  change some (stepAux (program (.compareBit digit)) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def differingBit (coins : Str) (d u : ℕ) (digit bit : Bool) (h : bit ≠ digit) :
    Run (live (.compareBit digit) (bit :: coins) d u 0 0) (done coins d u 0 0 (!bit)) 1 := by
  apply oneStep
  change some (stepAux (program (.compareBit digit)) none _) = _
  rw [program, stepAux_onPop]
  simp [store, h, emit, done, stepAux_write, stepAux]
  funext k
  cases k <;> rfl

private def noBits (d u : ℕ) (digit : Bool) :
    Run (live (.compareBit digit) [] d u 0 0) (done [] d u 0 0 false) 1 := by
  apply oneStep
  change some (stepAux (program (.compareBit digit)) none _) = _
  rw [program, stepAux_onPop]
  simp [store, emit, done, stepAux_write, stepAux]
  funext k
  cases k <;> rfl

private theorem loopRun (d : ℕ) (coins : Str) (u : ℕ) (hu : u < d) :
    ∃ cf : Config, Nonempty (Run (live .double coins d u 0 0) cf ((coins.length+1)*(5*d+6))) ∧
      cf.l = none ∧ cf.stk .output = [compare d coins u] := by
  induction coins generalizing u with
  | nil =>
    let v := rationalCoinRemainder d u
    let bit := rationalCoinDigit d u
    have run := thenRun (digitRun [] d u hu) (noBits d v bit)
    refine ⟨done [] d v 0 0 false, ⟨?_⟩, rfl, rfl⟩
    simpa only [List.length_nil, zero_add, one_mul] using run
  | cons bit coins ih =>
    let v := rationalCoinRemainder d u
    let b := rationalCoinDigit d u
    have hDigit := digitRun (bit :: coins) d u hu
    by_cases h : bit = b
    · obtain ⟨cf, ⟨hr⟩, hHalt, hOut⟩ := ih v (rationalCoinRemainder_lt d u hu)
      have hStep : Run (live (.compareBit b) (bit :: coins) d v 0 0) (live .double coins d v 0 0) 1 := by
        rw [h]
        exact matchingBit coins d v b
      refine ⟨cf, ⟨weaken (thenRun (thenRun hDigit hStep) hr) ?_⟩, hHalt, ?_⟩
      · rw [List.length_cons, Nat.add_mul (coins.length + 1) 1, Nat.one_mul]
        omega
      · simpa only [compare, show bit = rationalCoinDigit d u from h, if_true, v] using hOut
    · have hStep := differingBit coins d v b bit h
      refine ⟨done coins d v 0 0 (!bit), ⟨weaken (thenRun hDigit hStep) ?_⟩, rfl, ?_⟩
      · have hMin : 1 ≤ (bit :: coins).length + 1 := by omega
        simpa only [Nat.one_mul, Nat.add_assoc] using Nat.mul_le_mul_right (5*d+6) hMin
      · simp only [done, store, compare, if_neg (show bit ≠ rationalCoinDigit d u from h)]

/-- Compare a fair-coin string to the dyadic truncation of a rational
threshold. The running time is polynomial in the unary operands and coin count. -/
theorem compare_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d u : ℕ) (coins : Str), u < d →
      f (encNat d ++ (encNat u ++ coins)) = [compare d coins u] := by
  let Domain := {p : ℕ × ℕ × Str // p.2.1 < p.1}
  let input (p : Domain) := encNat p.val.1 ++ (encNat p.val.2.1 ++ p.val.2.2)
  let output (p : Domain) := [compare p.val.1 p.val.2.2 p.val.2.1]
  have hClock (p : Domain) :
      ∃ t ≤ ((input p).length+7)^3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t+1] (some (live .readD (input p) 0 0 0 0)) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    obtain ⟨⟨d, u, coins⟩, hu⟩ := p
    obtain ⟨cf, ⟨hLoop⟩, hHalt, hOut⟩ := loopRun d coins u hu
    have hRun := thenRun (thenRun (loadDRun d u coins) (loadURun d u coins)) hLoop
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      have hEq : live .readD (encNat d ++ (encNat u ++ coins)) 0 0 0 0 = cf := Option.some.inj he
      rw [← hEq] at hHalt
      cases hHalt
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he := hRun.evals_in_steps
    rw [ht] at he
    have hLen : (input ⟨(d, u, coins), hu⟩).length = d + u + coins.length + 2 := by
      simp [input, encNat]
      omega
    have hSteps := hRun.steps_le_m
    rw [ht] at hSteps
    refine ⟨t, ?_, cf, he, hHalt, hOut⟩
    rw [hLen]
    let L := d + u + coins.length + 2 + 7
    change t ≤ L^3
    have hLoad : d + 1 + (u + 1) ≤ L := by dsimp [L]; omega
    have hCount : coins.length + 1 ≤ L := by dsimp [L]; omega
    have hCost : 5*d+6 ≤ 6*L := by dsimp [L]; omega
    have hProduct := Nat.mul_le_mul hCount hCost
    have hL : 7 ≤ L := by dsimp [L]; omega
    nlinarith [Nat.mul_le_mul_right (L*L) hL, Nat.mul_le_mul_left L (show 1 ≤ L by omega)]
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .readD 7 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input p) =
          store (input p) 0 0 0 0 [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun d u coins h => hs ⟨(d,u,coins),h⟩⟩

end QSampVerif.RationalCoinMachine


