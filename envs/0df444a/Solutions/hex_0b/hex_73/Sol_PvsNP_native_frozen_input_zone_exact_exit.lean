-- Prove2me | solution 1 for PvsNP.native_frozen_input_zone_exact_exit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:02:02.2591+00:00
-- url     : https://prove2.me/submissions/e11ed362-7891-45f4-829d-b4ecb48c93fd

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

namespace PvsNP.InputZoneReplay

open Turing.MultiTapeTM.Universal

/-- Track only whether a zero was emitted, so an old positive event is sticky. -/
def track (tick : SCfg → SCfg × Option ℕ) (observed : SCfg × Bool) : SCfg × Bool :=
  let result := tick observed.1
  (result.1, observed.2 || result.2 == some 0)

def actual (d : Desc) (word : List ℕ) : (SCfg × Bool) → (SCfg × Bool) :=
  track (step d word)

def frozen (d : Desc) (symbol : Option ℕ) : (SCfg × Bool) → (SCfg × Bool) :=
  track (fun state => stepWith d state symbol)

theorem actual_eq_frozen_at_read (d : Desc) (word : List ℕ) (symbol : Option ℕ)
    (state : SCfg × Bool) (reads : inputSymbol word state.1.inputPos = symbol) :
    actual d word state = frozen d symbol state := by
  unfold actual frozen track
  rw [step_eq_stepWith, reads]

/-- The read guard runs over pre-step positions. A final transition may
leave the frozen input zone and emit zero during that same transition. -/
theorem actual_eq_frozen_through (d : Desc) (word : List ℕ) (symbol : Option ℕ)
    (start : SCfg × Bool) (steps : ℕ)
    (reads : ∀ i < steps,
      inputSymbol word (((frozen d symbol)^[i]) start).1.inputPos = symbol) :
    ((actual d word)^[steps]) start = ((frozen d symbol)^[steps]) start := by
  induction steps with
  | zero => rfl
  | succ steps previous =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        previous (fun i hi => reads i (Nat.lt_succ_of_lt hi))]
      exact actual_eq_frozen_at_read d word symbol _ (reads steps (Nat.lt_succ_self steps))

/-- A homogeneous zone can certify its exiting tick from its frozen
prefix. The next zone's checkpoint is the same actual state, including
an emission on the closing tick, regardless of the new read symbol. -/
theorem actual_zone_exit (d : Desc) (word : List ℕ) (symbol : Option ℕ)
    (start : SCfg × Bool) (steps lo hi : ℕ)
    (uniform : ∀ p, lo ≤ p → p ≤ hi → inputSymbol word p = symbol)
    (prior : ∀ i < steps,
      let p := (((frozen d symbol)^[i]) start).1.inputPos
      lo ≤ p ∧ p ≤ hi)
    (exit : let p := (((frozen d symbol)^[steps]) start).1.inputPos
      p < lo ∨ hi < p) :
    let exitState := ((actual d word)^[steps]) start
    exitState = ((frozen d symbol)^[steps]) start ∧
      (exitState.1.inputPos < lo ∨ hi < exitState.1.inputPos) := by
  have reads (i : ℕ) (hi : i < steps) :
      inputSymbol word (((frozen d symbol)^[i]) start).1.inputPos = symbol :=
    uniform _ (prior i hi).1 (prior i hi).2
  have reached := actual_eq_frozen_through d word symbol start steps reads
  exact ⟨reached, reached ▸ exit⟩

end PvsNP.InputZoneReplay

theorem solution (d : Desc) (word : List ℕ)
    (symbol : Option ℕ) (start : SCfg × Bool) (steps lo hi : ℕ) :
    let track := fun (tick : SCfg → SCfg × Option ℕ) (observed : SCfg × Bool) =>
      let result := tick observed.1
      (result.1, observed.2 || result.2 == some 0)
    let actual := track (step d word)
    let frozen := track (fun state => stepWith d state symbol)
    (∀ p, lo ≤ p → p ≤ hi → inputSymbol word p = symbol) →
    (∀ i < steps, let p := ((frozen^[i]) start).1.inputPos; lo ≤ p ∧ p ≤ hi) →
    (let p := ((frozen^[steps]) start).1.inputPos; p < lo ∨ hi < p) →
    let exitState := (actual^[steps]) start
    exitState = (frozen^[steps]) start ∧ (exitState.1.inputPos < lo ∨ hi < exitState.1.inputPos) := by
  exact PvsNP.InputZoneReplay.actual_zone_exit d word symbol start steps lo hi

#print axioms solution
