-- Prove2me | solution 1 for PvsNP.rule232_endpoint_from_nearest_equal_pair
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:24:24.288363+00:00
-- url     : https://prove2.me/submissions/6ff778a5-ffd7-4831-bd90-c66aedd838e1

import Mathlib

set_option autoImplicit false

namespace PvsNP.MajorityStablePairs

abbrev Row := ℤ → Bool

def majority (a b c : Bool) : Bool :=
  if a = c then a else b

def step (row : Row) (i : ℤ) : Bool :=
  majority (row (i - 1)) (row i) (row (i + 1))

def run (initial : Row) : ℕ → Row
  | 0 => initial
  | t + 1 => step (run initial t)

def Stable (row : Row) (i : ℤ) : Prop :=
  row (i - 1) = row i ∨ row (i + 1) = row i

/-- Strictly nearer cells do not already belong to an adjacent equal pair. -/
def ClearInside (row : Row) (i : ℤ) (d : ℕ) : Prop :=
  ∀ j : ℤ, i - (d : ℤ) < j → j < i + (d : ℤ) → ¬ Stable row j

/-- Clearance is exactly the absence of an equal intact edge inside the closed interval. -/
theorem clearInside_iff_no_equal_edge (a : Row) (i : ℤ) (d : ℕ) :
    ClearInside a i d ↔
      ∀ j : ℤ, i - (d : ℤ) ≤ j → j < i + (d : ℤ) → a j ≠ a (j + 1) := by
  constructor
  · intro clear j lower upper equal
    by_cases interior : i - (d : ℤ) < j
    · exact clear j interior upper (Or.inr equal.symm)
    · have earlier : j + 1 - 1 = j := by omega
      exact clear (j + 1) (by omega) (by omega) (Or.inl (by rw [earlier, equal]))
  · intro unequal j lower upper stable
    rcases stable with left | right
    · have later : j - 1 + 1 = j := by omega
      exact unequal (j - 1) (by omega) (by omega) (by rw [later, left])
    · exact unequal j (by omega) upper right.symm

def flip (time : ℕ) (bit : Bool) : Bool :=
  match time with
  | 0 => bit
  | t + 1 => !(flip t bit)

private theorem flip_neg (t : ℕ) (b : Bool) : flip t (!b) = flip (t + 1) b := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [flip, ih]

theorem flip_eq_parity (t : ℕ) (b : Bool) :
    flip t b = if t % 2 = 0 then b else !b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flip, ih]
    by_cases even : t % 2 = 0
    · have oddNext : (t + 1) % 2 ≠ 0 := by omega
      simp [even, oddNext]
    · have evenNext : (t + 1) % 2 = 0 := by omega
      simp [even, evenNext]

private theorem eq_neg_of_ne {a b : Bool} (different : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem step_stable {a : Row} {i : ℤ} (kept : Stable a i) : step a i = a i := by
  rcases kept with h | h <;> unfold step majority <;> rw [h] <;>
    split <;> first | rfl | exact ‹_ = _›

private theorem stable_step {a : Row} {i : ℤ} (kept : Stable a i) : Stable (step a) i := by
  classical
  rcases kept with left | right
  · have same : i - 1 + 1 = i := by omega
    have neighbor : Stable a (i - 1) := Or.inr (by rw [same, left])
    exact Or.inl ((step_stable neighbor).trans (left.trans (step_stable (Or.inl left)).symm))
  · have same : i + 1 - 1 = i := by omega
    have neighbor : Stable a (i + 1) := Or.inl (by rw [same, right])
    exact Or.inr ((step_stable neighbor).trans (right.trans (step_stable (Or.inr right)).symm))

/-- At times no greater than the distance to the nearest stable site,
the bit is the initial bit flipped once per step. -/
theorem alternating_value (a : Row) (t : ℕ) (i : ℤ) (clear : ClearInside a i t) :
    run a t i = flip t (a i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have atCenter : ¬ Stable a i := clear i (by push_cast; omega) (by push_cast; omega)
    have left : a (i - 1) = !(a i) := eq_neg_of_ne (fun h => atCenter (Or.inl h))
    have right : a (i + 1) = !(a i) := eq_neg_of_ne (fun h => atCenter (Or.inr h))
    have leftClear : ClearInside a (i - 1) t := by
      intro j lo hi
      apply clear j <;> push_cast <;> omega
    have rightClear : ClearInside a (i + 1) t := by
      intro j lo hi
      apply clear j <;> push_cast <;> omega
    change majority (run a t (i - 1)) (run a t i) (run a t (i + 1)) = _
    rw [ih _ leftClear, ih _ rightClear, left, right, majority, if_pos rfl, flip_neg]

private theorem left_front (a : Row) (d : ℕ) (i : ℤ) (clear : ClearInside a i d)
    (source : Stable a (i - (d : ℤ))) :
    Stable (run a d) i ∧ run a d i = a (i - (d : ℤ)) := by
  induction d generalizing i with
  | zero => simpa [run] using And.intro source (show a i = a (i - (0 : ℤ)) by simp)
  | succ d ih =>
    have atCenter : ¬ Stable a i := clear i (by push_cast; omega) (by push_cast; omega)
    have left : a (i - 1) = !(a i) := eq_neg_of_ne (fun h => atCenter (Or.inl h))
    have leftClear : ClearInside a (i - 1) d := by
      intro j lo hi
      apply clear j <;> push_cast <;> omega
    have same : (i - 1) - (d : ℤ) = i - ((d + 1 : ℕ) : ℤ) := by push_cast; omega
    have previous := ih (i - 1) leftClear (same.symm ▸ source)
    have freezes : run a (d + 1) (i - 1) = run a d (i - 1) := step_stable previous.1
    have current : run a (d + 1) i = run a d (i - 1) := by
      rw [alternating_value a (d + 1) i clear, alternating_value a d (i - 1) leftClear, left, flip_neg]
    exact ⟨Or.inl (freezes.trans current.symm), current.trans (previous.2.trans (congrArg a same))⟩

private def mirror (row : Row) : Row := fun i => row (-i)

private theorem run_mirror (a : Row) (t : ℕ) (i : ℤ) :
    run (mirror a) t i = run a t (-i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change majority (run (mirror a) t (i-1)) (run (mirror a) t i)
      (run (mirror a) t (i+1)) = majority (run a t (-i-1)) (run a t (-i)) (run a t (-i+1))
    have left : -(i - 1) = -i + 1 := by omega
    have right : -(i + 1) = -i - 1 := by omega
    rw [ih, ih, ih, left, right]
    generalize run a t (-i + 1) = higher
    generalize run a t (-i - 1) = lower
    by_cases same : higher = lower
    · rw [same]
    · simp only [majority, if_neg same, if_neg (Ne.symm same)]

private theorem stable_mirror (a : Row) (i : ℤ) :
    Stable (mirror a) i ↔ Stable a (-i) := by
  have left : -(i - 1) = -i + 1 := by omega
  have right : -(i + 1) = -i - 1 := by omega
  simp only [Stable, mirror, left, right, or_comm]

private theorem right_front (a : Row) (d : ℕ) (i : ℤ) (clear : ClearInside a i d)
    (source : Stable a (i + (d : ℤ))) :
    Stable (run a d) i ∧ run a d i = a (i + (d : ℤ)) := by
  have reflectedClear : ClearInside (mirror a) (-i) d := by
    intro j lo hi h
    exact clear (-j) (by omega) (by omega) ((stable_mirror a j).mp h)
  have same : -(-i - (d : ℤ)) = i + (d : ℤ) := by omega
  have reflectedSource : Stable (mirror a) (-i - (d : ℤ)) :=
    (stable_mirror _ _).mpr (same.symm ▸ source)
  obtain ⟨stable, value⟩ := left_front (mirror a) d (-i) reflectedClear reflectedSource
  have reflectedRun : run (mirror a) d = mirror (run a d) := funext (run_mirror a d)
  rw [reflectedRun, stable_mirror, neg_neg] at stable
  rw [run_mirror, neg_neg, mirror, same] at value
  exact ⟨stable, value⟩

private theorem persist (a : Row) (t k : ℕ) (i : ℤ) (s : Stable (run a t) i) :
    Stable (run a (t + k)) i ∧ run a (t + k) i = run a t i := by
  induction k with
  | zero => exact ⟨s, rfl⟩
  | succ k ih => exact ⟨stable_step ih.1, (step_stable ih.1).trans ih.2⟩

/-- Once the nearest initial stable site is reached, the query site
keeps its bit forever. Either side is valid in the event of a tie. -/
theorem nearest_stable_value (a : Row) (i j : ℤ) (d T : ℕ) (before : d ≤ T)
    (side : j = i - (d : ℤ) ∨ j = i + (d : ℤ)) (nearest : ClearInside a i d)
    (source : Stable a j) : run a T i = a j := by
  obtain ⟨stays, value⟩ : Stable (run a d) i ∧ run a d i = a j := by
    rcases side with same | same
    · subst j
      exact left_front a d i nearest source
    · subst j
      exact right_front a d i nearest source
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le before
  exact (persist a d k i stays).2.trans value

/-- A stable site on each boundary of the nearest-distance interval
means both sources already have the same initial bit. -/
theorem tied_sources_agree (a : Row) (i : ℤ) (d : ℕ)
    (clear : ClearInside a i d) (left : Stable a (i - (d : ℤ)))
    (right : Stable a (i + (d : ℤ))) : a (i - (d : ℤ)) = a (i + (d : ℤ)) :=
  (nearest_stable_value a i _ d d le_rfl (Or.inl rfl) clear left).symm.trans
    (nearest_stable_value a i _ d d le_rfl (Or.inr rfl) clear right)


end PvsNP.MajorityStablePairs

theorem solution (seed : ℤ → Bool) (state : ℕ → ℤ → Bool)
    (initial : ∀ i, state 0 i = seed i)
    (step : ∀ t i, state (t+1) i =
      if state t (i-1) = state t (i+1) then state t (i-1) else state t i)
    (T : ℕ) (z : ℤ) :
    let stable := fun i : ℤ => seed (i-1) = seed i ∨ seed (i+1) = seed i
    let clear := fun d : ℕ => ∀ j : ℤ, z - (d : ℤ) < j → j < z + (d : ℤ) → ¬ stable j
    (clear T → state T z = if T % 2 = 0 then seed z else !(seed z)) ∧
    (∀ d ≤ T, ∀ j : ℤ, (j = z - (d : ℤ) ∨ j = z + (d : ℤ)) →
      clear d → stable j → state T z = seed j) := by
  have stateEq (t : ℕ) (i : ℤ) : state t i = PvsNP.MajorityStablePairs.run seed t i := by
    induction t generalizing i with
    | zero => exact initial i
    | succ t ih =>
      rw [step, PvsNP.MajorityStablePairs.run, PvsNP.MajorityStablePairs.step,
        PvsNP.MajorityStablePairs.majority, ih (i-1), ih i, ih (i+1)]
  dsimp only
  rw [stateEq]
  constructor
  · intro clear
    rw [PvsNP.MajorityStablePairs.alternating_value seed T z clear,
      PvsNP.MajorityStablePairs.flip_eq_parity]
  · intro d before j side clear stable
    exact PvsNP.MajorityStablePairs.nearest_stable_value seed z j d T before side clear stable
