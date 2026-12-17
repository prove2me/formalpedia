-- Prove2me | Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine
-- name    : weight55_residual_replay_engine
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:22:36.516367+00:00
-- url     : https://prove2.me/theorems/bad8861b-e8a2-5dff-af3a-c248736dca20
-- title:
--   Ordinary Weight-55 RUP proof engine
-- statement:
--   An ordinary reverse-unit-propagation proof engine. Its generic advance lemma derives one new satisfiable clause from explicit clause indices and surviving literal pivots; every numerical side condition is checked by Lean’s kernel. It contains no custom elaborator, metaprogramming monad, or direct declaration injection.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate; a finite, kernel-checkable component of the residual cell-exclusion proof.

import Definitions.hex_7a.hex_60.Def_weight55_residual_replay_base

namespace OptReplay

/-- Literals are numbered in adjacent positive-negative pairs. -/
def holds (a : Nat → Bool) (i : Nat) : Bool := if i % 2 = 0 then a (i / 2) else !(a (i / 2))
def dual (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1
def Sat (a : Nat → Bool) (c : Nat) : Prop := ∃ i, c.testBit i = true ∧ holds a i = true
def singleton (i : Nat) : Nat := 2^i
def submask (x y : Nat) : Bool := (x &&& y) == x

private theorem sat_mono {a x y} (h : submask x y = true) (sx : Sat a x) : Sat a y := by
  obtain ⟨i, hi, lit⟩ := sx
  have eq : x &&& y = x := beq_iff_eq.mp h
  have := congrArg (fun n : Nat => n.testBit i) eq
  exact ⟨i, by simpa [Nat.testBit_and, hi] using this, lit⟩

private theorem sat_or {a x y} : Sat a (x ||| y) ↔ Sat a x ∨ Sat a y := by
  simp only [Sat, Nat.testBit_or, Bool.or_eq_true]
  grind

private theorem sat_single {a i} : Sat a (singleton i) ↔ holds a i = true := by
  simp [Sat, singleton, Nat.testBit_two_pow]

private theorem opposite (a : Nat → Bool) (i : Nat) : holds a (dual i) = !holds a i := by
  unfold dual holds
  split <;> rename_i h
  · rw [if_neg (by omega : ¬ (i+1)%2=0), show (i+1)/2=i/2 by omega]
  · rw [if_pos (by omega : (i-1)%2=0), show (i-1)/2=i/2 by omega]
    simp

/-- Each hint gives a previous clause number and a proposed surviving literal.
    An empty remainder is the terminal conflict. -/
def rup (db : Nat → Nat) (limit excluded : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (j,p) :: more =>
    j < limit && (if more.isEmpty then submask (db j) excluded
      else submask (db j) (excluded ||| singleton p) &&
        rup db limit (excluded ||| singleton (dual p)) more)

theorem rup_sound {db limit excluded hints a}
    (h : rup db limit excluded hints = true)
    (previous : ∀ j < limit, Sat a (db j)) : Sat a excluded := by
  classical
  apply Classical.byContradiction
  intro bad
  induction hints generalizing excluded with
  | nil => simp [rup] at h
  | cons jp more ih =>
    rcases jp with ⟨j,p⟩
    simp only [rup, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨smaller, h⟩ := h
    have sj := previous j smaller
    split at h
    · exact bad (sat_mono h sj)
    · obtain ⟨incl, rest⟩ := Bool.and_eq_true_iff.mp h
      have sp := (sat_or.mp (sat_mono incl sj)).resolve_left bad
      have off : ¬ Sat a (excluded ||| singleton (dual p)) := by
        rw [sat_or, sat_single, opposite, sat_single.mp sp]
        simp [bad]
      exact ih rest off


theorem force (a : Nat → Bool) (excluded clause pivot next : Nat)
    (inc : submask clause (excluded ||| singleton pivot) = true)
    (upd : (excluded ||| singleton (dual pivot)) = next)
    (covered : Sat a clause) (missing : ¬ Sat a excluded) : ¬ Sat a next := by
  have lit := sat_single.mp ((sat_or.mp (sat_mono inc covered)).resolve_left missing)
  rw [← upd, sat_or, sat_single, opposite, lit]
  simp [missing]

theorem conflict (a : Nat → Bool) (excluded clause : Nat)
    (inc : submask clause excluded = true) (covered : Sat a clause) (missing : ¬ Sat a excluded) :
    False := missing (sat_mono inc covered)

theorem finish (a : Nat → Bool) (c : Nat) (f : (¬ Sat a c) → False) : Sat a c :=
  Classical.byContradiction f

theorem ltChecked (x y : Nat) (h : decide (x < y) = true) : x < y := of_decide_eq_true h

def Before (db : Nat → Nat) (a : Nat → Bool) (hi : Nat) := ∀ j < hi, Sat a (db j)
def Span (db : Nat → Nat) (lo hi : Nat) := ∀ a, Before db a lo → Before db a hi

theorem advance (db : Nat → Nat) (i : Nat)
    (step : ∀ a, Before db a i → Sat a (db i)) : Span db i (i+1) := by
  intro a prev j hj
  by_cases h : j = i
  · exact h ▸ step a prev
  · exact prev j (by omega)

theorem join (db : Nat → Nat) (lo mid hi : Nat) (l : Span db lo mid) (r : Span db mid hi) :
    Span db lo hi := fun a h => r a (l a h)


/-- One derived row preserves satisfiability when its RUP side conditions hold. -/
theorem advanceRup (db : Nat → Nat) (i : Nat) (hints : List (Nat × Nat))
    (ok : rup db i (db i) hints = true) : Span db i (i+1) := by
  exact advance db i (fun a prev => rup_sound ok prev)

end OptReplay


