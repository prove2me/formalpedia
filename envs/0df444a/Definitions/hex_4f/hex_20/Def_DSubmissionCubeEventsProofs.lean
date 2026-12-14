-- Prove2me | Definitions.hex_4f.hex_20.Def_DSubmissionCubeEventsProofs
-- name    : DSubmissionCubeEventsProofs
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:14:55.070794+00:00
-- url     : https://prove2.me/theorems/4f20dcff-14fe-5534-9982-b7440feef9d7
-- title:
--   D module Submission.Cube.EventsProofs
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_89.hex_f4.Def_DSubmissionCubeRunsProofs

set_option autoImplicit false

/-!
# Event flags count the local runs

Proof of `Cube.Schedule.starts_add_ends` (same statement, name `starts_add_ends_proof`):
source preparations (`srcStart`, first event of an outgoing run at the source) plus
destination finishes (`dstEnd`, last event of an incoming run at the destination) number
exactly the local runs, summed over all vertices.

Per vertex the orientation list `l = incident es S` satisfies
`nruns l = startsT l + endsF l` (`nruns_eq_starts_add_ends`), where `startsT` counts the
first entries of `true` runs and `endsF` the last entries of `false` runs; the event flags
of the edges with source (destination) `S` are exactly these entries
(`startsT_filterMap`, `endsF_filterMap`). Validity gives `src ≠ dst`.
-/

namespace Cube.EventsProofs

open Finset Cube.RunsProofs

/-! ## Run starts and ends of a Boolean list -/

/-- Number of entries `true` whose predecessor (initially `prev`) is not `true`. -/
def startsAux : Option Bool → List Bool → ℕ
  | _, [] => 0
  | prev, v :: l => (if v = true ∧ prev ≠ some true then 1 else 0) + startsAux (some v) l

/-- First entries of the `true` runs. -/
def startsT (l : List Bool) : ℕ := startsAux none l

/-- Last entries of the `false` runs. -/
def endsF : List Bool → ℕ
  | [] => 0
  | v :: l => (if v = false ∧ l.head? ≠ some false then 1 else 0) + endsF l

lemma startsAux_add_endsF (prev : Option Bool) (l : List Bool) :
    startsAux prev l + endsF l + (if prev = some true ∧ l.head? = some true then 1 else 0) =
      nruns l := by
  induction l generalizing prev with
  | nil => simp [startsAux, endsF, nruns]
  | cons v t ih =>
    have := ih (some v)
    rw [startsAux, endsF, nruns_cons]
    simp only [List.head?_cons]
    generalize t.head? = o at this ⊢
    generalize startsAux (some v) t = A at this ⊢
    generalize endsF t = B at this ⊢
    generalize nruns t = C at this ⊢
    cases v <;> cases prev <;> (try rename_i b; cases b) <;> cases o <;>
      (try rename_i w; cases w) <;> simp at this ⊢ <;> omega

lemma nruns_eq_starts_add_ends (l : List Bool) : nruns l = startsT l + endsF l := by
  have := startsAux_add_endsF none l
  simp only [reduceCtorEq, false_and, if_false, add_zero] at this
  exact this.symm

lemma startsAux_append (prev : Option Bool) (l : List Bool) (v : Bool) :
    startsAux prev (l ++ [v]) =
      startsAux prev l + if v = true ∧ l.getLast?.or prev ≠ some true then 1 else 0 := by
  induction l generalizing prev with
  | nil =>
    by_cases hv : v = true <;> by_cases hp : prev = some true <;> simp [startsAux, hv, hp]
  | cons w l ih =>
    rw [List.cons_append, startsAux, startsAux, ih, List.getLast?_cons]
    cases h : l.getLast? <;> simp [h, add_assoc]

/-! ## Per-vertex flags -/

variable {α : Type*}

lemma startsT_filterMap (f : α → Option Bool) (es : List α) :
    startsT (es.filterMap f) = ∑ n ∈ range es.length,
      if (es[n]?).bind f = some true ∧ ((es.take n).filterMap f).getLast? ≠ some true
      then 1 else 0 := by
  induction es using List.reverseRecOn with
  | nil => simp [startsT, startsAux]
  | append_singleton es e ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ]
    have hpre : ∀ n ∈ range es.length,
        (if ((es ++ [e])[n]?).bind f = some true ∧
            (((es ++ [e]).take n).filterMap f).getLast? ≠ some true then 1 else 0) =
        if (es[n]?).bind f = some true ∧ ((es.take n).filterMap f).getLast? ≠ some true
        then 1 else 0 := by
      intro n hn
      rw [mem_range] at hn
      rw [List.getElem?_append_left hn, List.take_append_of_le_length hn.le]
    rw [sum_congr rfl hpre, ← ih, List.getElem?_concat_length, List.take_left]
    simp only [Option.bind_some, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    unfold startsT
    split
    · rename_i h; simp [h]
    · rename_i v h
      rw [startsAux_append]
      cases v <;> simp [h]

lemma endsF_filterMap (f : α → Option Bool) (es : List α) :
    endsF (es.filterMap f) = ∑ n ∈ range es.length,
      if (es[n]?).bind f = some false ∧ ((es.drop (n + 1)).filterMap f).head? ≠ some false
      then 1 else 0 := by
  induction es with
  | nil => simp [endsF]
  | cons e es ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_succ, List.drop_succ_cons, List.getElem?_cons_zero,
      Option.bind_some, List.drop_zero]
    rw [← ih, List.filterMap_cons]
    cases h : f e with
    | none => simp
    | some v => cases v <;> simp [endsF, add_comm]

/-! ## Counting over `mapIdx` -/

lemma countP_mapIdx {β : Type*} (F : ℕ → α → β) (p : β → Bool) (l : List α) :
    (l.mapIdx F).countP p = ∑ n ∈ range l.length,
      match l[n]? with
      | some a => if p (F n a) then 1 else 0
      | none => 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.mapIdx_concat, List.countP_append, ih, List.length_append, List.length_singleton,
      sum_range_succ, List.getElem?_concat_length]
    congr 1
    · refine sum_congr rfl fun n hn => ?_
      rw [List.getElem?_append_left (mem_range.1 hn)]
    all_goals simp [List.countP_cons]

/-! ## The theorem -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma src_ne_dst {e : Algebra.Edge ι} (hv : e.Valid) : e.src ≠ e.dst := by
  unfold Algebra.Edge.Valid at hv
  unfold Algebra.Edge.dst
  cases h : e.up <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · intro h'; have : e.sym ∈ e.src.erase e.sym := h' ▸ hv; simp at this
  · intro h'; exact hv (h' ▸ mem_insert_self _ _)

omit [Fintype ι] in
lemma orient_true (S : Finset ι) (e : Algebra.Edge ι) :
    Schedule.orient S e = some true ↔ e.src = S := by
  unfold Schedule.orient; split_ifs <;> simp_all

omit [Fintype ι] in
lemma orient_false (S : Finset ι) {e : Algebra.Edge ι} (hv : e.Valid) :
    Schedule.orient S e = some false ↔ e.dst = S := by
  have hne := src_ne_dst hv
  unfold Schedule.orient
  by_cases h1 : e.src = S
  · subst h1
    rw [if_pos rfl]
    constructor
    · intro h; cases h
    · intro h; exact absurd h.symm hne
  · by_cases h2 : e.dst = S <;> simp [h1, h2]

theorem starts_add_ends_proof (es : List (Algebra.Edge ι)) (hv : ∀ e ∈ es, e.Valid) :
    (Schedule.events es).countP (·.srcStart) + (Schedule.events es).countP (·.dstEnd) =
      ∑ S, Schedule.runs es S := by
  have hruns : ∀ S, Schedule.runs es S = startsT (Schedule.incident es S) +
      endsF (Schedule.incident es S) := by
    intro S
    rw [Schedule.runs, length_destutter, nruns_eq_starts_add_ends]
  simp only [hruns, sum_add_distrib, Schedule.incident, startsT_filterMap, endsF_filterMap]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  unfold Schedule.events
  rw [countP_mapIdx, countP_mapIdx]
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    cases h : es[n]? with
    | none => simp
    | some e =>
      simp only [Option.bind_some, orient_true, ite_and]
      rw [Finset.sum_ite_eq univ e.src]
      simp [Schedule.lastOrient]
  · refine sum_congr rfl fun n _ => ?_
    cases h : es[n]? with
    | none => simp
    | some e =>
      have hve := hv e (List.mem_of_getElem? h)
      simp only [Option.bind_some, orient_false _ hve, ite_and]
      rw [Finset.sum_ite_eq univ e.dst]
      simp [Schedule.nextOrient]


