-- Prove2me | Definitions.hex_2f.hex_28.Def_NS_TuringMachine
-- name    : NS_TuringMachine
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:03:53.127109+00:00
-- url     : https://prove2.me/theorems/2f288685-98cd-5bc0-9aed-87af1c2a7407
-- title:
--   Nielsen–Semita: TuringMachine
-- statement:
--   A concrete deterministic single-tape Turing machine over the alphabet $\{\text{blank},0,1\}$, with start/accept/reject states and a transition function. Configurations, initialization, one step, and $n$-step iteration are defined. $\mathrm{TMDecidesInTime}$ and $\mathrm{TMVerifiesInTime}$ give clocked decision and certificate verification: the machine halts within the time bound on all admissible inputs, accepting exactly the language members (resp. iff some bounded certificate is accepted).
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L171-L233

import Mathlib
import Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF

namespace NielsenSemitaLogic
structure TuringMachine where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  transition : Fin numStates → Option Bool → Fin numStates × Option Bool × Bool

structure TMConfig (M : TuringMachine) where
  state : Fin M.numStates
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)

def TMInit (M : TuringMachine) (input : List (Option Bool)) : TMConfig M :=
  match input with
  | [] => ⟨M.start, [], none, []⟩
  | a :: rest => ⟨M.start, [], a, rest⟩

def TMStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.accept ∨ cfg.state = M.reject then
    cfg
  else
    let res := M.transition cfg.state cfg.head
    let q' := res.1
    let sym' := res.2.1
    let dir := res.2.2
    if dir then
      match cfg.right with
      | [] => ⟨q', sym' :: cfg.left, none, []⟩
      | r :: rs => ⟨q', sym' :: cfg.left, r, rs⟩
    else
      match cfg.left with
      | [] => ⟨q', [], none, sym' :: cfg.right⟩
      | l :: ls => ⟨q', ls, l, sym' :: cfg.right⟩

def TMRun (M : TuringMachine) : ℕ → TMConfig M → TMConfig M
  | 0, cfg => cfg
  | n + 1, cfg => TMRun M n (TMStep M cfg)

def TMDecidesInTime (L : Language) (t : ℕ → ℕ) : Prop :=
  ∃ M : TuringMachine, ∀ w : List Bool,
    let final := TMRun M (t w.length) (TMInit M (w.map some))
    (final.state = M.accept ∨ final.state = M.reject) ∧
    (final.state = M.accept ↔ w ∈ L)

def TMVerifiesInTime (L : Language) (t p : ℕ → ℕ) : Prop :=
  ∃ M : TuringMachine, ∀ w : List Bool,
    (∀ cert : List Bool, cert.length ≤ p w.length →
      let final := TMRun M (t w.length)
        (TMInit M (w.map some ++ [none] ++ cert.map some))
      final.state = M.accept ∨ final.state = M.reject) ∧
    (w ∈ L ↔ ∃ cert : List Bool, cert.length ≤ p w.length ∧
      (TMRun M (t w.length)
        (TMInit M (w.map some ++ [none] ++ cert.map some))).state = M.accept)

end NielsenSemitaLogic


