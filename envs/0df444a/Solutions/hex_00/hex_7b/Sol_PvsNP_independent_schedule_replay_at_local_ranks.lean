-- Prove2me | solution 1 for PvsNP.independent_schedule_replay_at_local_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:25.637877+00:00
-- url     : https://prove2.me/submissions/e7673c96-3a01-4ef7-bb29-5baf79c845d5

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.IndependentScheduleReplay

variable {Port State M : Type*} [DecidableEq Port]

open scoped BigOperators

def advanceOne (advance : Port → State → State) (state : Port → State) (i : Port) :
    Port → State :=
  Function.update state i (advance i (state i))

/-- Each port follows its own clock, measured by its count in the schedule. -/
theorem replay_port_at_rank (advance : Port → State → State) (schedule : List Port)
    (initial : Port → State) (i : Port) :
    (schedule.foldl (advanceOne advance) initial) i =
      (advance i)^[schedule.count i] (initial i) := by
  induction schedule generalizing initial with
  | nil => rfl
  | cons a rest ih =>
      rw [List.foldl_cons, ih]
      by_cases same : a = i
      · subst a
        rw [List.count_cons_self, Function.iterate_succ_apply]
        simp [advanceOne]
      · rw [List.count_cons_of_ne same]
        simp only [advanceOne, Function.update_of_ne (Ne.symm same)]

section Output
variable [Fintype Port] [CommMonoid M]

def localEmit (step : Port → State → State × M) (i : Port) (s : State × M) :
    State × M :=
  ((step i s.1).1, s.2 * (step i s.1).2)

def globalEmit (step : Port → State → State × M)
    (s : (Port → State) × M) (i : Port) : (Port → State) × M :=
  (Function.update s.1 i (step i (s.1 i)).1, s.2 * (step i (s.1 i)).2)

def combine (parts : Port → State × M) : (Port → State) × M :=
  (fun i => (parts i).1, ∏ i, (parts i).2)

private theorem combine_one (step : Port → State → State × M) (s : Port → State × M) (i : Port) :
    combine (advanceOne (localEmit step) s i) = globalEmit step (combine s) i := by
  have updateFirst :
      (fun j => ((advanceOne (localEmit step) s i) j).1) =
      Function.update (fun j => (s j).1) i ((step i (s i).1).1) := by
    funext j
    by_cases same : j = i
    · subst j
      simp [advanceOne, localEmit]
    · simp only [advanceOne, Function.update_of_ne same]
  have updateSecond :
      (fun j => ((advanceOne (localEmit step) s i) j).2) =
      Function.update (fun j => (s j).2) i ((s i).2 * (step i (s i).1).2) := by
    funext j
    by_cases same : j = i
    · subst j
      simp [advanceOne, localEmit]
    · simp only [advanceOne, Function.update_of_ne same]
  refine Prod.ext updateFirst ?_
  change (∏ j, ((advanceOne (localEmit step) s i) j).2) =
    (∏ j, (s j).2) * (step i (s i).1).2
  rw [show (∏ j, ((advanceOne (localEmit step) s i) j).2) =
    ∏ j, Function.update (fun j => (s j).2) i ((s i).2 * (step i (s i).1).2) j from
      congrArg (fun f : Port → M => ∏ j, f j) updateSecond]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ (fun j => (s j).2) (Finset.mem_univ i)]
  ac_rfl

private theorem combine_schedule (step : Port → State → State × M) (schedule : List Port)
    (initial : Port → State × M) :
    combine (schedule.foldl (advanceOne (localEmit step)) initial) =
      schedule.foldl (globalEmit step) (combine initial) := by
  induction schedule generalizing initial with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons, ih, combine_one]

/-- The global replay is determined by each local event count and the
product of the independently accumulated commutative observations. -/
theorem independent_replay_output_at_ranks (step : Port → State → State × M) (schedule : List Port)
    (initial : Port → State × M) :
    schedule.foldl (globalEmit step) (combine initial) =
      (fun i => ((localEmit step i)^[schedule.count i] (initial i)).1,
        ∏ i, ((localEmit step i)^[schedule.count i] (initial i)).2) := by
  rw [← combine_schedule]
  unfold combine
  simp only [replay_port_at_rank]

end Output

inductive OutputMark
  | empty | one | malformed
  deriving DecidableEq

def OutputMark.join : OutputMark → OutputMark → OutputMark
  | .empty, y => y
  | x, .empty => x
  | _, _ => .malformed

instance : CommMonoid OutputMark where
  one := .empty
  mul := OutputMark.join
  one_mul x := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

def mark (w : List ℕ) : OutputMark :=
  if w = [] then .empty else if w = [1] then .one else .malformed

theorem mark_singleton_one (w : List ℕ) : mark w = .one ↔ w = [1] := by
  by_cases zero : w = []
  · simp [zero, mark]
  · by_cases single : w = [1] <;> simp [mark, zero, single]

theorem mark_append (u v : List ℕ) : mark (u ++ v) = mark u * mark v := by
  by_cases uEmpty : u = []
  · subst u
    rfl
  by_cases vEmpty : v = []
  · subst v
    have eq : mark [] = (1 : OutputMark) := rfl
    simp only [List.append_nil, eq, mul_one]
  have both : u ++ v ≠ [] := by simp [uEmpty]
  have long : u ++ v ≠ [1] := by
    intro eq
    have length := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at length
    have a : 0 < u.length := List.length_pos_iff.mpr uEmpty
    have b : 0 < v.length := List.length_pos_iff.mpr vEmpty
    omega
  simp only [mark, both, long, uEmpty, vEmpty, if_false]
  by_cases uOne : u = [1] <;> by_cases vOne : v = [1] <;> simp [uOne, vOne] <;> rfl

end PvsNP.IndependentScheduleReplay

theorem solution {Port State M : Type} [DecidableEq Port] [Fintype Port] [CommMonoid M]
    (step : Port → State → State × M) (schedule : List Port)
    (initial : Port → State × M) :
    let localStep := fun (i : Port) (s : State × M) =>
      ((step i s.1).1, s.2 * (step i s.1).2)
    let global := fun (s : (Port → State) × M) (i : Port) =>
      (Function.update s.1 i (step i (s.1 i)).1, s.2 * (step i (s.1 i)).2)
    schedule.foldl global (fun i => (initial i).1, ∏ i, (initial i).2) =
      (fun i => ((localStep i)^[schedule.count i] (initial i)).1,
        ∏ i, ((localStep i)^[schedule.count i] (initial i)).2) := by
  exact PvsNP.IndependentScheduleReplay.independent_replay_output_at_ranks step schedule initial
