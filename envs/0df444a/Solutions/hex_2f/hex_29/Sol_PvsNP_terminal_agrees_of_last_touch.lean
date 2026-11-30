-- Prove2me | solution 1 for PvsNP.terminal_agrees_of_last_touch
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:04:21.453555+00:00
-- url     : https://prove2.me/submissions/5d861ae4-7d72-4399-b3f6-60f6403384cb

import Lean.Elab.Tactic.Omega

set_option autoImplicit false

universe u v

theorem solution {Cell : Type u} {Symbol : Type v}
    (scope : Nat → Cell → Bool) (observe : Cell → Prop)
    (source replacement : Nat → Cell → Symbol) (horizon : Nat)
    (initial : ∀ p, observe p → source 0 p = replacement 0 p)
    (outside : ∀ i < horizon, ∀ p, observe p → scope i p = false →
      source (i + 1) p = source i p ∧ replacement (i + 1) p = replacement i p)
    (last : ∀ i < horizon, ∀ p, observe p → scope i p = true →
      (∀ j, i < j → j < horizon → scope j p = false) →
        source (i + 1) p = replacement (i + 1) p) :
    ∀ p, observe p → source horizon p = replacement horizon p := by
  intro p observes
  have initialValue := initial p observes
  have unchanged (i : Nat) (hi : i < horizon) (quiet : scope i p = false) :=
    outside i hi p observes quiet
  have agreement (i : Nat) (hi : i < horizon) (touched : scope i p = true)
      (quiet : ∀ j, i < j → j < horizon → scope j p = false) :=
    last i hi p observes touched quiet
  clear initial outside last observes
  induction horizon with
  | zero => exact initialValue
  | succ n ih =>
    cases mark : scope n p with
    | true => exact agreement n (by omega) mark (fun _ after before => by omega)
    | false =>
      have before := unchanged n (by omega) mark
      rw [before.1, before.2]
      apply ih
      · intro i hi
        exact unchanged i (by omega)
      · intro i hi touches quiet
        apply agreement i (by omega) touches
        intro j after bound
        by_cases final : j = n
        · simpa only [final] using mark
        · exact quiet j after (by omega)
