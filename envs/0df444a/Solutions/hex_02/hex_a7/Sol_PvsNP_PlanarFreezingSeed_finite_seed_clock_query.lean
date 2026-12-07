-- Prove2me | solution 1 for PvsNP.PlanarFreezingSeed.finite_seed_clock_query
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:05:31.838122+00:00
-- url     : https://prove2.me/submissions/e476d324-955d-42f2-b28e-3b12b6a752d6

import Mathlib

set_option autoImplicit false

namespace PvsNP.PlanarFreezingSeed

def evolve {A : Type} (rule : A → A → A → A) (seed : ℤ → A) : ℕ → ℤ → A
  | 0 => seed
  | t+1 => fun x => rule (evolve rule seed t (x-1)) (evolve rule seed t x)
      (evolve rule seed t (x+1))

abbrev Cell (A : Type) := Option (Bool × A)

def isSeed {A : Type} (cell : Cell A) : Bool := (cell.map Prod.fst).getD false

def update {A : Type} (f : A → A → A → A) (blank : A)
    (here left right lowerLeft lowerCenter lowerRight : Cell A) : Cell A :=
  here.orElse fun _ =>
    if isSeed left || isSeed right then some (true, blank)
    else do
      let l ← lowerLeft
      let c ← lowerCenter
      let r ← lowerRight
      pure (false, f l.2 c.2 r.2)

/-- Negative rows remain empty, so only the nonnegative part of the plane
needs to be stored. At row zero the three parents are always absent. -/
def run {A : Type} (f : A → A → A → A) (blank : A) (seed : ℤ → Option A) :
    ℕ → ℕ → ℤ → Cell A
  | 0, y, x => if y = 0 then (seed x).map (fun a => (true, a)) else none
  | t+1, y, x =>
    let prior := run f blank seed t
    let parent := match y with
      | 0 => fun _ => none
      | row+1 => prior row
    update f blank (prior y x) (prior y (x-1)) (prior y (x+1))
      (parent (x-1)) (parent x) (parent (x+1))

theorem retains {A : Type} (f : A → A → A → A) (blank : A) (seed : ℤ → Option A)
    (t y : ℕ) (x : ℤ) (symbol : Bool × A) (present : run f blank seed t y x = some symbol) :
    run f blank seed (t+1) y x = some symbol := by
  simp [run, update, present]

private theorem retains_seed {A : Type} (f : A → A → A → A) (blank : A)
    (seed : ℤ → Option A) (x : ℤ) (symbol : A) (present : seed x = some symbol) (t : ℕ) :
    run f blank seed t 0 x = some (true, symbol) := by
  induction t with
  | zero => simp [run, present]
  | succ t ih => exact retains _ _ _ _ _ _ _ ih

/-- Even if a site fills before its upper deadline, its payload is correct. -/
theorem sound {A : Type} (f : A → A → A → A) (blank : A) (seed : ℤ → Option A)
    (t y : ℕ) (x : ℤ) :
    run f blank seed t y x = none ∨
      run f blank seed t y x =
        some (decide (y=0), evolve f (fun p => (seed p).getD blank) y x) := by
  induction t generalizing y x with
  | zero =>
    cases y with
    | zero =>
      cases h : seed x <;> simp [run, evolve, h]
    | succ y => simp [run]
  | succ t ih =>
    rcases ih y x with empty | filled
    · cases y with
      | zero =>
        have unset : seed x = none := by
          cases h : seed x with
          | none => rfl
          | some a =>
            have fixed := retains_seed f blank seed x a h t
            rw [empty] at fixed
            contradiction
        by_cases spread : (isSeed (run f blank seed t 0 (x-1)) ||
            isSeed (run f blank seed t 0 (x+1))) = true
        · right
          simp [run, update, empty, spread, evolve, unset]
        · left
          simp [run, update, empty, spread]
      | succ y =>
        have noSeed (p : ℤ) : isSeed (run f blank seed t (y+1) p) = false := by
          rcases ih (y+1) p with cell | cell <;> simp [isSeed, cell]
        rcases ih y (x-1) with l | l <;> rcases ih y x with c | c <;>
          rcases ih y (x+1) with r | r <;>
          simp [run, update, empty, noSeed, l, c, r, evolve]
    · exact Or.inr (retains _ _ _ _ _ _ _ filled)

/-- At row y and column x the fill time is at most 2y + |x|. -/
theorem filled_by {A : Type} (f : A → A → A → A) (blank : A) (seed : ℤ → Option A)
    (source : ∃ symbol, seed 0 = some symbol) (t y : ℕ) (x : ℤ)
    (low : 2 * (y : ℤ) - x ≤ (t : ℤ)) (high : 2 * (y : ℤ) + x ≤ (t : ℤ)) :
    ∃ symbol, run f blank seed t y x = some symbol := by
  induction t generalizing y x with
  | zero =>
    have height : y = 0 := by omega
    have pos : x = 0 := by omega
    subst y
    subst x
    obtain ⟨a, ha⟩ := source
    exact ⟨(true, a), by simp [run, ha]⟩
  | succ t ih =>
    push_cast at low high
    cases h : run f blank seed t y x with
    | some symbol => exact ⟨symbol, retains _ _ _ _ _ _ _ h⟩
    | none =>
      cases y with
      | zero =>
        have seedFlag (p : ℤ) (a : Bool × A) (loaded : run f blank seed t 0 p = some a) :
            isSeed (run f blank seed t 0 p) = true := by
          rcases sound f blank seed t 0 p with unfilled | genuine
          · rw [unfilled] at loaded
            contradiction
          · simp [isSeed, genuine]
        rcases lt_trichotomy x 0 with negative | zero | positive
        · obtain ⟨a, loaded⟩ := ih 0 (x+1) (by push_cast; omega) (by push_cast; omega)
          refine ⟨(true, blank), ?_⟩
          simp [run, update, h, seedFlag _ _ loaded, Bool.or_true]
        · subst x
          obtain ⟨a, ha⟩ := source
          have fixed := retains_seed f blank seed 0 a ha t
          rw [h] at fixed
          contradiction
        · obtain ⟨a, loaded⟩ := ih 0 (x-1) (by push_cast; omega) (by push_cast; omega)
          refine ⟨(true, blank), ?_⟩
          simp [run, update, h, seedFlag _ _ loaded]
      | succ y =>
        push_cast at low high
        obtain ⟨l, hl⟩ := ih y (x-1) (by omega) (by omega)
        obtain ⟨c, hc⟩ := ih y x (by omega) (by omega)
        obtain ⟨r, hr⟩ := ih y (x+1) (by omega) (by omega)
        by_cases spread : (isSeed (run f blank seed t (y+1) (x-1)) ||
            isSeed (run f blank seed t (y+1) (x+1))) = true
        · exact ⟨(true, blank), by simp [run, update, h, spread]⟩
        · exact ⟨(false, f l.2 c.2 r.2), by simp [run, update, h, spread, hl, hc, hr]⟩

/-- The physical clock can be queried directly. The payload at the selected
row equals the line dynamics at the exact rounded-down half clock. -/
theorem clock_query {A : Type} (f : A → A → A → A) (blank : A) (seed : ℤ → Option A)
    (source : ∃ symbol, seed 0 = some symbol) (clock : ℕ) :
    run f blank seed clock (clock/2) 0 =
      some (decide (clock/2 = 0), evolve f (fun p => (seed p).getD blank) (clock/2) 0) := by
  have deadline : 2 * (((clock/2 : ℕ) : ℤ)) ≤ (clock : ℤ) := by omega
  obtain ⟨a, ha⟩ := filled_by f blank seed source clock (clock/2) 0
    (by simpa using deadline) (by simpa using deadline)
  rcases sound f blank seed clock (clock/2) 0 with absent | exactPayload
  · rw [absent] at ha
    contradiction
  · exact exactPayload

#print axioms clock_query

end PvsNP.PlanarFreezingSeed

open PvsNP.PlanarFreezingSeed

theorem solution {A : Type} (f : A → A → A → A) (blank : A)
    (seed : ℤ → Option A) (source : ∃ a, seed 0 = some a)
    (frames : ℕ → ℕ → ℤ → Option (Bool × A))
    (initial : ∀ y x,
      frames 0 y x = if y=0 then (seed x).map (fun a => (true, a)) else none)
    (next : ∀ t y x,
      let old := frames t
      let lower := if y=0 then fun _ : ℤ => none else old (y-1)
      let isSeed := fun (cell : Option (Bool × A)) => (cell.map Prod.fst).getD false
      frames (t+1) y x = (old y x).orElse fun _ =>
        if isSeed (old y (x-1)) || isSeed (old y (x+1)) then some (true, blank)
        else do
          let l ← lower (x-1)
          let c ← lower x
          let r ← lower (x+1)
          pure (false, f l.2 c.2 r.2))
    (clock : ℕ) :
    let line : ℤ → A := Nat.rec (fun x : ℤ => (seed x).getD blank)
      (fun _ prior x => f (prior (x-1)) (prior x) (prior (x+1))) (clock/2)
    frames clock (clock/2) 0 = some (decide (clock/2=0), line 0) := by
  have equalFrames (t : ℕ) : frames t = run f blank seed t := by
    induction t with
    | zero =>
      funext y x
      exact initial y x
    | succ t ih =>
      funext y x
      have transition := next t y x
      dsimp only at transition
      rw [ih] at transition
      cases y <;> simpa [run,update,isSeed] using transition
  have equalLine (row : ℕ) :
      evolve f (fun x => (seed x).getD blank) row =
        Nat.rec (fun x : ℤ => (seed x).getD blank)
          (fun _ prior x => f (prior (x-1)) (prior x) (prior (x+1))) row := by
    induction row with
    | zero => rfl
    | succ row ih =>
      rw [evolve, ih]
  dsimp only
  rw [equalFrames, clock_query f blank seed source clock, equalLine]
