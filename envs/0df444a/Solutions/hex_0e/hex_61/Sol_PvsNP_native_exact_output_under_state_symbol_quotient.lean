-- Prove2me | solution 1 for PvsNP.native_exact_output_under_state_symbol_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:55:30.244367+00:00
-- url     : https://prove2.me/submissions/46341d7a-308e-43b9-b84d-25f85a4b1497

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.NativeObservationalQuotient

open Turing.MultiTapeTM.Universal

abbrev WorkAct := Option (Option ℕ) × SignType

def noWork : WorkAct := (none, .zero)

def defaultAct : Act := ⟨.zero, [], none, none⟩

def selected (d : Desc) (key : Key) : Act :=
  ((d.table.find? (·.1 = key)).map Prod.snd).getD defaultAct

def workProject (symbol : ℕ → ℕ) (a : WorkAct) : WorkAct :=
  (a.1.map (Option.map symbol), a.2)

def tapeProject (symbol : ℕ → ℕ) (t : Tape) : Tape :=
  ⟨t.head, t.left.map (Option.map symbol), t.right.map (Option.map symbol)⟩

def configProject (control symbol : ℕ → ℕ) (c : SCfg) : SCfg :=
  ⟨c.state.map control, c.inputPos, c.workTapes.map (tapeProject symbol)⟩

def keyProject (control symbol : ℕ → ℕ) (key : Key) : Key :=
  ⟨control key.state, key.input, key.work.map (Option.map symbol)⟩

def actionProject (control symbol : ℕ → ℕ) (a : Act) : Act :=
  ⟨a.inputTape, a.workTapes.map (workProject symbol), a.output, a.state.map control⟩

def normalizeWork : ℕ → List WorkAct → List WorkAct
  | 0, _ => []
  | n + 1, [] => noWork :: normalizeWork n []
  | n + 1, a :: as => a :: normalizeWork n as

theorem normalizeWork_list (n : ℕ) (actions : List WorkAct) :
    normalizeWork n actions = actions.take n ++ List.replicate (n - actions.length) noWork := by
  induction n generalizing actions with
  | zero => simp [normalizeWork]
  | succ n ih =>
      cases actions with
      | nil => simp [normalizeWork, ih, List.replicate_succ]
      | cons a actions => simp [normalizeWork, ih, Nat.succ_sub_succ_eq_sub]

def normalize (n : ℕ) (a : Act) : Act := { a with workTapes := normalizeWork n a.workTapes }

@[simp] theorem read_project (symbol : ℕ → ℕ) (t : Tape) :
    (tapeProject symbol t).read = t.read.map symbol := by
  rcases t with ⟨head, left, _ | ⟨value, rest⟩⟩ <;> rfl

theorem work_apply_project (symbol : ℕ → ℕ) (t : Tape) (a : WorkAct) :
    tapeProject symbol (t.apply a) =
      (tapeProject symbol t).apply (workProject symbol a) := by
  rcases t with ⟨head, left, right⟩
  rcases a with ⟨_ | value, _ | _ | _⟩ <;>
    cases left <;> cases right <;> rfl

theorem applyTapes_project (symbol : ℕ → ℕ) (tapes : List Tape) (acts : List WorkAct) :
    (applyTapes tapes acts).map (tapeProject symbol) =
      applyTapes (tapes.map (tapeProject symbol)) (acts.map (workProject symbol)) := by
  induction tapes generalizing acts with
  | nil => simp [applyTapes]
  | cons t tapes ih =>
      cases acts with
      | nil => rfl
      | cons a acts =>
          simp only [applyTapes, List.map_cons, work_apply_project, ih]

@[simp] theorem applyTapes_no_acts (tapes : List Tape) : applyTapes tapes [] = tapes := by
  cases tapes <;> rfl

theorem applyTapes_normalize (tapes : List Tape) (acts : List WorkAct) :
    applyTapes tapes (normalizeWork tapes.length acts) = applyTapes tapes acts := by
  induction tapes generalizing acts with
  | nil => rfl
  | cons t tapes ih =>
      cases acts with
      | nil => simp only [List.length_cons, normalizeWork, applyTapes, noWork, Tape.apply,
          Option.elim_none, Tape.move, ih, applyTapes_no_acts]
      | cons a acts =>
          simp only [List.length_cons, normalizeWork, applyTapes, ih]

def applyWith (a : Act) (c : SCfg) (input : Option ℕ) : SCfg × Option ℕ :=
  (⟨a.state, moveInput c.inputPos input a.inputTape, applyTapes c.workTapes a.workTapes⟩, a.output)

def resultProject (control symbol : ℕ → ℕ) (result : SCfg × Option ℕ) : SCfg × Option ℕ :=
  (configProject control symbol result.1, result.2)

theorem applyWith_project (control symbol : ℕ → ℕ) (a : Act) (c : SCfg) (input : Option ℕ) :
    resultProject control symbol (applyWith a c input) =
      applyWith (actionProject control symbol a) (configProject control symbol c) input := by
  simp only [resultProject, applyWith, configProject, actionProject, applyTapes_project]

theorem applyWith_normalize (a : Act) (c : SCfg) (input : Option ℕ) :
    applyWith (normalize c.workTapes.length a) c input = applyWith a c input := by
  simp only [normalize, applyWith, applyTapes_normalize]

theorem live_step_selected (d : Desc) (c : SCfg) (input : Option ℕ) (q : ℕ)
    (live : c.state = some q) :
    stepWith d c input = applyWith (selected d ⟨q, input, c.workTapes.map Tape.read⟩) c input := by
  simp only [stepWith, live]
  unfold selected
  cases d.table.find? (fun row => decide (row.1 = ⟨q, input, c.workTapes.map Tape.read⟩))
  · simp [applyWith, defaultAct, moveInput]
  · simp [applyWith]

def compatibleAt (control symbol : ℕ → ℕ) (d quotient : Desc) (c : SCfg) (input : Option ℕ) :
    Prop :=
  ∀ q, c.state = some q →
    let key : Key := ⟨q, input, c.workTapes.map Tape.read⟩
    normalize c.workTapes.length (actionProject control symbol (selected d key)) =
      normalize c.workTapes.length (selected quotient (keyProject control symbol key))

/-- Compatible effective actions imply exact agreement after projecting
the state and work symbols. Input movement and the output are unchanged. -/
theorem native_step_project (control symbol : ℕ → ℕ) (d quotient : Desc)
    (c : SCfg) (input : Option ℕ) (agree : compatibleAt control symbol d quotient c input) :
    resultProject control symbol (stepWith d c input) =
      stepWith quotient (configProject control symbol c) input := by
  cases h : c.state with
  | none => simp [stepWith, configProject, resultProject, h]
  | some q =>
      have abstractLive : (configProject control symbol c).state = some (control q) := by
        simp [configProject, h]
      have readKey : (configProject control symbol c).workTapes.map Tape.read =
          (c.workTapes.map Tape.read).map (Option.map symbol) := by
        simp only [configProject, List.map_map, Function.comp_def, read_project]
      have len : (configProject control symbol c).workTapes.length = c.workTapes.length := by
        simp [configProject]
      rw [live_step_selected d c input q h, applyWith_project,
        live_step_selected quotient _ input _ abstractLive, readKey,
        ← applyWith_normalize (actionProject control symbol _) (configProject control symbol c),
        ← applyWith_normalize (selected quotient _) (configProject control symbol c), len]
      exact congrArg (fun a => applyWith a (configProject control symbol c) input) (agree q h)

def outProject (control symbol : ℕ → ℕ) (c : SCfg × List ℕ) : SCfg × List ℕ :=
  (configProject control symbol c.1, c.2)

theorem native_stepOut_project (control symbol : ℕ → ℕ) (d quotient : Desc)
    (input : List ℕ) (c : SCfg × List ℕ)
    (agree : compatibleAt control symbol d quotient c.1 (inputSymbol input c.1.inputPos)) :
    outProject control symbol (stepOut d input c) =
      stepOut quotient input (outProject control symbol c) := by
  have exact := native_step_project control symbol d quotient c.1 (inputSymbol input c.1.inputPos) agree
  change resultProject control symbol (stepWith d c.1 (inputSymbol input c.1.inputPos)) =
    stepWith quotient (configProject control symbol c.1)
      (inputSymbol input (configProject control symbol c.1).inputPos) at exact
  rw [← step_eq_stepWith, ← step_eq_stepWith] at exact
  exact congrArg (fun r : SCfg × Option ℕ => (r.1, c.2 ++ r.2.toList)) exact

theorem config_project_init (control symbol : ℕ → ℕ) (d quotient : Desc)
    (tapes : quotient.tapes = d.tapes) (initial : quotient.q₀ = control d.q₀) :
    configProject control symbol (init d) = init quotient := by
  simp [configProject, init, tapes, initial, tapeProject]

/-- A closed invariant containing the initial configuration suffices for
a native quotient to have the same exact output and halt flag at all clocks. -/
theorem native_simulate_quotient (control symbol : ℕ → ℕ) (d quotient : Desc)
    (input : List ℕ) (safe : SCfg → Prop)
    (tapes : quotient.tapes = d.tapes) (initial : quotient.q₀ = control d.q₀)
    (start : safe (init d))
    (closed : ∀ c, safe c → safe (step d input c).1)
    (agree : ∀ c, safe c → compatibleAt control symbol d quotient c (inputSymbol input c.inputPos))
    (time : ℕ) :
    simulate d input time = simulate quotient input time := by
  let run := fun n => (stepOut d input)^[n] (init d, [])
  let coarseRun := fun n => (stepOut quotient input)^[n] (init quotient, [])
  have sim : ∀ n, safe (run n).1 ∧ outProject control symbol (run n) = coarseRun n := by
    intro n
    induction n with
    | zero => exact ⟨start, congrArg (fun c => (c, [])) (config_project_init control symbol d quotient tapes initial)⟩
    | succ n ih =>
        dsimp only [run, coarseRun] at *
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨closed _ ih.1, ?_⟩
        rw [native_stepOut_project control symbol d quotient input _ (agree _ ih.1), ih.2]
  have final := (sim time).2
  have observation (c : SCfg × List ℕ) :
      ((outProject control symbol c).2, (outProject control symbol c).1.state.isNone) =
      (c.2, c.1.state.isNone) := by
    cases h : c.1.state <;> simp [outProject, configProject, h]
  exact (observation (run time)).symm.trans
    (congrArg (fun c : SCfg × List ℕ => (c.2, c.1.state.isNone)) final)

end PvsNP.NativeObservationalQuotient

theorem solution (control symbol : ℕ → ℕ)
    (d quotient : Turing.MultiTapeTM.Universal.Desc) (input : List ℕ)
    (safe : Turing.MultiTapeTM.Universal.SCfg → Prop)
    (tapes : quotient.tapes = d.tapes) (initial : quotient.q₀ = control d.q₀)
    (start : safe (Turing.MultiTapeTM.Universal.init d))
    (closed : ∀ c, safe c → safe (Turing.MultiTapeTM.Universal.step d input c).1)
    (time : ℕ) :
    let get := fun (m : Turing.MultiTapeTM.Universal.Desc) (key : Turing.MultiTapeTM.Universal.Key) =>
      ((m.table.find? (fun row => decide (row.1 = key))).map Prod.snd).getD
        ⟨.zero, [], none, none⟩
    let pad := fun (n : ℕ) (actions : List (Option (Option ℕ) × SignType)) =>
      actions.take n ++ List.replicate (n - actions.length) (none, .zero)
    (∀ c, safe c → ∀ q, c.state = some q →
      let read := Turing.MultiTapeTM.Universal.inputSymbol input c.inputPos
      let old := c.workTapes.map Turing.MultiTapeTM.Universal.Tape.read
      let a := get d ⟨q, read, old⟩
      let b := get quotient ⟨control q, read, old.map (Option.map symbol)⟩
      a.inputTape = b.inputTape ∧ a.output = b.output ∧ a.state.map control = b.state ∧
        pad c.workTapes.length (a.workTapes.map (fun entry => (entry.1.map (Option.map symbol), entry.2))) =
          pad c.workTapes.length b.workTapes) →
    Turing.MultiTapeTM.Universal.simulate d input time =
      Turing.MultiTapeTM.Universal.simulate quotient input time := by
  dsimp only
  intro agree
  apply PvsNP.NativeObservationalQuotient.native_simulate_quotient control symbol d quotient input
    safe tapes initial start closed _ time
  intro c hc q hq
  dsimp only
  have fields :=  agree c hc q hq
  unfold PvsNP.NativeObservationalQuotient.normalize PvsNP.NativeObservationalQuotient.actionProject
  simp only [PvsNP.NativeObservationalQuotient.normalizeWork_list,
    PvsNP.NativeObservationalQuotient.noWork]
  unfold PvsNP.NativeObservationalQuotient.selected PvsNP.NativeObservationalQuotient.keyProject
    PvsNP.NativeObservationalQuotient.defaultAct
  rcases fields with ⟨inputMove, output, state, work⟩
  rw [show PvsNP.NativeObservationalQuotient.workProject symbol =
      (fun entry => (entry.1.map (Option.map symbol), entry.2)) from rfl]
  rw [inputMove, output, state, work]
