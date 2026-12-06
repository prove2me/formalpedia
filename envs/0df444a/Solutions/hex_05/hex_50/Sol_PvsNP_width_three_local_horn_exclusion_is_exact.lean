-- Prove2me | solution 1 for PvsNP.width_three_local_horn_exclusion_is_exact
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:02.701409+00:00
-- url     : https://prove2.me/submissions/727338cd-cd99-4ee6-8b95-a39fc0e1f563

import Mathlib

set_option autoImplicit false

namespace PvsNP.LocalHornLeastModel

variable {Site Symbol : Type*}

/-- A single synchronous update with two named neighbors. -/
def evolution (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) : ℕ → Site → Symbol
  | 0 => initial
  | t + 1 => fun i =>
      let row := evolution left right rule initial t
      rule (row (left i)) (row i) (row (right i))

/-- Two-premise Horn rules, with auxiliary atoms for the first two reads. -/
structure Model (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) where
  cell : ℕ → Site → Symbol → Prop
  pair : ℕ → Site → Symbol → Symbol → Prop
  seeded : ∀ i, cell 0 i (initial i)
  seesPair : ∀ t < limit, ∀ i a b, cell t (left i) a → cell t i b → pair t i a b
  evolves : ∀ t < limit, ∀ i a b c, pair t i a b → cell t (right i) c → cell (t + 1) i (rule a b c)

/-- The literal computed tableau, with no extra positive atoms. -/
def exactModel (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) : Model left right rule initial limit where
  cell t i a := evolution left right rule initial t i = a
  pair t i a b := evolution left right rule initial t (left i) = a ∧
    evolution left right rule initial t i = b
  seeded _ := rfl
  seesPair _ _ _ _ _ h₁ h₂ := ⟨h₁, h₂⟩
  evolves t _ i a b c h₁ h₂ := by
    change rule (evolution left right rule initial t (left i))
      (evolution left right rule initial t i) (evolution left right rule initial t (right i)) =
      rule a b c
    rw [h₁.1, h₁.2, h₂]

/-- Every satisfying assignment of the positive formula includes the
true run. No exclusivity axioms on symbols are needed. -/
theorem forcedCell {left right : Site → Site} {rule : Symbol → Symbol → Symbol → Symbol}
    {initial : Site → Symbol} {limit : ℕ} (m : Model left right rule initial limit)
    (t : ℕ) (bound : t ≤ limit) :
    ∀ i, m.cell t i (evolution left right rule initial t i) := by
  induction t with
  | zero => exact m.seeded
  | succ t ih =>
    intro i
    have step : t < limit := by omega
    have previous := ih step.le
    exact m.evolves t step i _ _ _ (m.seesPair t step i _ _ (previous _) (previous _)) (previous _)

/-- Adding just one negative query literal is unsatisfiable exactly
when it asks to exclude the actual terminal symbol. -/
theorem forbidding_actual_unsat (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) (site : Site) (excluded : Symbol) :
    (¬ ∃ m : Model left right rule initial limit, ¬ m.cell limit site excluded) ↔
    evolution left right rule initial limit site = excluded := by
  constructor
  · intro unsat
    by_contra unequal
    exact unsat ⟨exactModel left right rule initial limit, unequal⟩
  · rintro actual ⟨m, forbids⟩
    exact forbids (actual ▸ forcedCell m limit le_rfl site)


end PvsNP.LocalHornLeastModel

theorem solution {Site Symbol : Type}
    (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) (site : Site) (excluded : Symbol)
    (evolution : ℕ → Site → Symbol)
    (start : evolution 0 = initial)
    (advance : ∀ t i, evolution (t + 1) i =
      rule (evolution t (left i)) (evolution t i) (evolution t (right i))) :
    (¬ ∃ (cell : ℕ → Site → Symbol → Prop) (pair : ℕ → Site → Symbol → Symbol → Prop),
      (∀ i, cell 0 i (initial i)) ∧
      (∀ t < limit, ∀ i a b, cell t (left i) a → cell t i b → pair t i a b) ∧
      (∀ t < limit, ∀ i a b c, pair t i a b → cell t (right i) c →
        cell (t+1) i (rule a b c)) ∧ ¬ cell limit site excluded) ↔
    evolution limit site = excluded := by
  have same (t : ℕ) : evolution t =
      PvsNP.LocalHornLeastModel.evolution left right rule initial t := by
    induction t with
    | zero => exact start
    | succ t ih =>
      funext i
      rw [advance, ih]
      rfl
  rw [same limit]
  have equivalent :
      (∃ (cell : ℕ → Site → Symbol → Prop) (pair : ℕ → Site → Symbol → Symbol → Prop),
        (∀ i, cell 0 i (initial i)) ∧
        (∀ t < limit, ∀ i a b, cell t (left i) a → cell t i b → pair t i a b) ∧
        (∀ t < limit, ∀ i a b c, pair t i a b → cell t (right i) c →
          cell (t+1) i (rule a b c)) ∧ ¬ cell limit site excluded) ↔
      ∃ m : PvsNP.LocalHornLeastModel.Model left right rule initial limit, ¬ m.cell limit site excluded := by
    constructor
    · rintro ⟨cell, pair, seed, sees, step, forbid⟩
      exact ⟨⟨cell, pair, seed, sees, step⟩, forbid⟩
    · rintro ⟨m, forbid⟩
      exact ⟨m.cell, m.pair, m.seeded, m.seesPair, m.evolves, forbid⟩
  rw [equivalent]
  exact PvsNP.LocalHornLeastModel.forbidding_actual_unsat left right rule initial limit site excluded
