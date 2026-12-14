-- Prove2me | Definitions.hex_58.hex_9a.Def_DSubmissionCubeCountingRuns
-- name    : DSubmissionCubeCountingRuns
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:25:59.258477+00:00
-- url     : https://prove2.me/theorems/589aef32-7afa-52c7-89d2-31877c3f8b98
-- title:
--   D module Submission.Cube.CountingRuns
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4f.hex_20.Def_DSubmissionCubeEventsProofs
import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2

set_option autoImplicit false

/-! # Run and event counts of the three passes, and event-bill sums

For one bank of the cube step the three passes run over the event tables of `upEdges m`,
`downEdges m`, `upEdges m`. Over the three passes:
* `nOut m`: outgoing runs (events with `srcStart`), each paying one `prep`;
* `nIn m`: incoming runs (events with `dstEnd`), each paying one `fin`;
* `nEv m`: events, each paying one `mix` (and at most one `add`).

`nOut_add_nIn_le`: `nOut + nIn ≤ 3·2^m(8⌊√m⌋+12)` (`starts_add_ends_proof`,
`total_runs_proof`, `runs_down_proof`); `nEv_eq`: `nEv = 3·m·2^(m-1)`.

The bill lemmas are generic in the per-event bill: if the bill of an event is at most
`P` at `srcStart`, plus `M`, plus `F` at `dstEnd`, the bill of the pass is at most
`outRuns·P + len·M + inRuns·F` (`sum_events_le`); a bill that adds `p_src`, `p_ev`,
`p_dst` in the same pattern adds exactly `outRuns·p_src + len·p_ev + inRuns·p_dst`
(`sum_events_add`). This is how the stage prices of the event loop sum to the price of
`Design.bankCalls nOut nEv nIn srcCalls edgeCalls dstCalls` (`price_bankCalls_proof`). -/

namespace Cube.Counting
open Finset Cube.Schedule
noncomputable section

section Generic
variable {ι : Type*} [DecidableEq ι]

/-- Outgoing runs of one pass: events with `srcStart`. -/
def outRuns (es : List (Algebra.Edge ι)) : ℕ := (events es).countP (·.srcStart)

/-- Incoming runs of one pass: events with `dstEnd`. -/
def inRuns (es : List (Algebra.Edge ι)) : ℕ := (events es).countP (·.dstEnd)

theorem events_length (es : List (Algebra.Edge ι)) : (events es).length = es.length := by
  unfold events; exact List.length_mapIdx

theorem out_add_in [Fintype ι] (es : List (Algebra.Edge ι)) (hv : ∀ e ∈ es, e.Valid) :
    outRuns es + inRuns es = ∑ S, runs es S :=
  EventsProofs.starts_add_ends_proof es hv

/-- The index sum of an `Option.elim` over a list is the sum of the map. -/
theorem sum_getElem?_elim {α : Type*} (l : List α) (g : α → ℕ) :
    ∑ i ∈ range l.length, (l[i]?).elim 0 g = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some]
    rw [ih, add_comm]

theorem list_sum_le {α : Type*} (l : List α) (g : α → ℕ) (s d : α → Bool) (P M F : ℕ)
    (hg : ∀ e ∈ l, g e ≤ (if s e then P else 0) + M + (if d e then F else 0)) :
    (l.map g).sum ≤ l.countP s * P + l.length * M + l.countP d * F := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hg x (by simp)
    have h2 := ih (fun e he => hg e (by simp [he]))
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
    split_ifs at h1 ⊢ <;> simp_all <;> nlinarith

theorem list_sum_add {α : Type*} (l : List α) (g g' : α → ℕ) (s d : α → Bool) (P M F : ℕ)
    (hg : ∀ e ∈ l, g' e = g e + (if s e then P else 0) + M + (if d e then F else 0)) :
    (l.map g').sum = (l.map g).sum + l.countP s * P + l.length * M + l.countP d * F := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hg x (by simp)
    have h2 := ih (fun e he => hg e (by simp [he]))
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
    rw [h1, h2]
    split_ifs <;> simp_all <;> ring

/-- **Pass bill.** -/
theorem sum_events_le (es : List (Algebra.Edge ι)) (g : Event ι → ℕ) (P M F : ℕ)
    (hg : ∀ e ∈ events es, g e ≤ (if e.srcStart then P else 0) + M + (if e.dstEnd then F else 0)) :
    ∑ i ∈ range es.length, ((events es)[i]?).elim 0 g ≤
      outRuns es * P + es.length * M + inRuns es * F := by
  rw [← events_length es, sum_getElem?_elim]
  exact list_sum_le _ g (·.srcStart) (·.dstEnd) P M F hg

/-- **Pass bill, linear part.** -/
theorem sum_events_add (es : List (Algebra.Edge ι)) (g g' : Event ι → ℕ) (P M F : ℕ)
    (hg : ∀ e ∈ events es, g' e = g e + (if e.srcStart then P else 0) + M + (if e.dstEnd then F else 0)) :
    ∑ i ∈ range es.length, ((events es)[i]?).elim 0 g' =
      ∑ i ∈ range es.length, ((events es)[i]?).elim 0 g +
        outRuns es * P + es.length * M + inRuns es * F := by
  rw [← events_length es, sum_getElem?_elim, sum_getElem?_elim]
  exact list_sum_add _ g g' (·.srcStart) (·.dstEnd) P M F hg

end Generic

/-! ## The three passes of the cube -/

/-- Outgoing runs over the three passes. -/
def nOut (m : ℕ) : ℕ := outRuns (upEdges m) + outRuns (downEdges m) + outRuns (upEdges m)
/-- Incoming runs over the three passes. -/
def nIn (m : ℕ) : ℕ := inRuns (upEdges m) + inRuns (downEdges m) + inRuns (upEdges m)
/-- Events over the three passes. -/
def nEv (m : ℕ) : ℕ := (upEdges m).length + (downEdges m).length + (upEdges m).length

theorem downEdges_length (m : ℕ) : (downEdges m).length = m * 2 ^ (m - 1) := by
  rw [downEdges, List.length_map, List.length_reverse, ScheduleProofs.upEdges_length_proof]

theorem nEv_eq (m : ℕ) : nEv m = 3 * (m * 2 ^ (m - 1)) := by
  rw [nEv, downEdges_length, ScheduleProofs.upEdges_length_proof]; ring

theorem nEv_le (m : ℕ) : nEv m ≤ 2 * m * 2 ^ m := by
  rw [nEv_eq]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; nlinarith [Nat.one_le_two_pow (n := m - 1)]

/-- Runs over the three passes. -/
theorem nOut_add_nIn (m : ℕ) :
    nOut m + nIn m = 3 * ∑ S : Finset (Fin m), runs (upEdges m) S := by
  have h1 := out_add_in (upEdges m) ScheduleProofs.upEdges_valid_proof
  have h2 := out_add_in (downEdges m) ScheduleProofs.downEdges_valid_proof
  have h3 : ∑ S : Finset (Fin m), runs (downEdges m) S = ∑ S : Finset (Fin m), runs (upEdges m) S :=
    sum_congr rfl fun S _ => RunsProofs.runs_down_proof S
  unfold nOut nIn
  omega

theorem nOut_add_nIn_le (m : ℕ) : nOut m + nIn m ≤ 3 * (2 ^ m * (8 * Nat.sqrt m + 12)) := by
  rw [nOut_add_nIn]
  exact Nat.mul_le_mul_left _ RunsProofs.total_runs_proof

/-- A crude form: `nOut + nIn ≤ 60·m·2^m` once `m ≥ 1`. -/
theorem nOut_add_nIn_le' (m : ℕ) (hm : 1 ≤ m) : nOut m + nIn m ≤ 60 * m * 2 ^ m := by
  have h := nOut_add_nIn_le m
  have hs : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
  have : 3 * (2 ^ m * (8 * Nat.sqrt m + 12)) ≤ 60 * m * 2 ^ m := by
    have : 8 * Nat.sqrt m + 12 ≤ 20 * m := by omega
    calc 3 * (2 ^ m * (8 * Nat.sqrt m + 12)) ≤ 3 * (2 ^ m * (20 * m)) := by gcongr
      _ = 60 * m * 2 ^ m := by ring
  omega

/-! ## The price of the bank call list -/

open AdaptiveDFT.PreparedRectangleInvoice (price)

theorem price_append (pr : ℕ → ℕ) (x y : List ℕ) : price pr (x ++ y) = price pr x + price pr y := by
  simp [price]

theorem price_flatten_replicate (pr : ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    price pr (List.replicate n l).flatten = n * price pr l := by
  induction n with
  | zero => simp [price]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, price_append, ih]; ring

/-- `Design.price_bankCalls`, proved. -/
theorem price_bankCalls_proof (pr : ℕ → ℕ) (nOut nEv nIn : ℕ) (sc ec dc : List ℕ) :
    price pr (Design.bankCalls nOut nEv nIn sc ec dc) =
      nOut * price pr sc + nEv * price pr ec + nIn * price pr dc := by
  unfold Design.bankCalls
  rw [price_append, price_append, price_flatten_replicate, price_flatten_replicate,
    price_flatten_replicate]

theorem mem_bankCalls {nOut nEv nIn : ℕ} {sc ec dc : List ℕ} {u : ℕ}
    (hu : u ∈ Design.bankCalls nOut nEv nIn sc ec dc) : u ∈ sc ∨ u ∈ ec ∨ u ∈ dc := by
  unfold Design.bankCalls at hu
  simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hu
  rcases hu with (⟨l, ⟨-, rfl⟩, h⟩ | ⟨l, ⟨-, rfl⟩, h⟩) | ⟨l, ⟨-, rfl⟩, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end
end Cube.Counting


