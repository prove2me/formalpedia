-- Prove2me | Definitions.hex_70.hex_84.Def_DSubmissionCubeBankBill
-- name    : DSubmissionCubeBankBill
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:16:28.824377+00:00
-- url     : https://prove2.me/theorems/7084d144-eebf-5cb7-a8cc-933c19d91e0f
-- title:
--   D module Submission.Cube.BankBill
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_32.hex_f0.Def_DSubmissionCubeBankSem3
import Definitions.hex_af.hex_b1.Def_DSubmissionCubeEdgeRAMContracts
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_4f.hex_20.Def_DSubmissionCubeEventsProofs
import Definitions.hex_89.hex_f4.Def_DSubmissionCubeRunsProofs
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false

/-! # The bill of one cube bank: ordinary part `bankOrd` and callback list `bankCalls`

The bank program of the cube (`Cube.BankRAM.bank` on the edge stages `Cube.EdgeRAM.prep/mix/
add/fin`) runs three passes over the event tables of `upEdges m`, `downEdges m`, `upEdges m`
(`Cube.BankSem.bank_run`). Its bill is
`bankWork W 2^m 2^low e zc za + passBill(up) + passBill(down) + passBill(up)`, where every
pass pays, per event (`LoopProofs.evBill`), one `prep` at `srcStart`, one `mix`, one `add`
unless `dstStart`, one `fin` at `dstEnd`, plus the rebuild tolls.

With the stage works `prepWork + price p srcCalls`, `mixWork + price p edgeCalls`, `addWork`,
`finWork + price p dstCalls` (`EdgeRAM.*_contract`) the bill splits (`bill_split`) as
`bankOrd k + price p (Design.bankCalls nOut nEv nIn srcCalls edgeCalls dstCalls)`, with
* `nOut m` (outgoing runs, `srcStart` events), `nEv m` (events), `nIn m` (incoming runs,
  `dstEnd` events), summed over the three passes;
* `bankOrd k` the bill at the ordinary stage works.

`bankCalls k` is that list followed by `sentinelCallbacks` once (the value proofs quote those
widths: `EdgeRAM.EdgeSetup.calls`), so `price p (bankCalls k)` is the callback part of the
bill plus `price p (sentinels k)`.

Unfolding lemmas: `passBill_eq` (a pass bill in closed form over the run counts),
`bankOrd_eq`, `price_bankCalls`, `mem_bankCalls`, `nOut_add_nIn` (runs over the cube). -/

namespace Cube.BankBill
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open AdaptiveDFT.PreparedRectangleInvoice (price)
open Cube.WidthPlan
open Cube.Schedule (events Event)
noncomputable section

/-! ## Run counts of one pass -/

section Generic
variable {ι : Type*} [DecidableEq ι]

/-- Outgoing runs of one pass: events with `srcStart` (one `prep` each). -/
def outRuns (es : List (Algebra.Edge ι)) : ℕ := (events es).countP (·.srcStart)

/-- Incoming runs of one pass: events with `dstEnd` (one `fin` each). -/
def inRuns (es : List (Algebra.Edge ι)) : ℕ := (events es).countP (·.dstEnd)

/-- Events extending an accumulator: no `dstStart` (one `add` each). -/
def addRuns (es : List (Algebra.Edge ι)) : ℕ := (events es).countP fun e => !e.dstStart

theorem events_length (es : List (Algebra.Edge ι)) : (events es).length = es.length :=
  Cube.DelayedProofs.events_length es

theorem addRuns_le (es : List (Algebra.Edge ι)) : addRuns es ≤ es.length :=
  (List.countP_le_length).trans (events_length es).le

theorem outRuns_le (es : List (Algebra.Edge ι)) : outRuns es ≤ es.length :=
  (List.countP_le_length).trans (events_length es).le

theorem inRuns_le (es : List (Algebra.Edge ι)) : inRuns es ≤ es.length :=
  (List.countP_le_length).trans (events_length es).le

/-- The first event starts its source run. -/
theorem outRuns_pos (es : List (Algebra.Edge ι)) (hne : es ≠ []) : 0 < outRuns es := by
  have h0 : 0 < (events es).length := by
    rw [events_length]; exact List.length_pos_iff.mpr hne
  unfold outRuns
  refine List.countP_pos_iff.mpr ⟨(events es)[0], List.getElem_mem h0, ?_⟩
  simp [events, Schedule.lastOrient]

/-- The last event ends its destination run. -/
theorem inRuns_pos (es : List (Algebra.Edge ι)) (hne : es ≠ []) : 0 < inRuns es := by
  have hl : 0 < es.length := List.length_pos_iff.mpr hne
  have h0 : es.length - 1 < (events es).length := by rw [events_length]; omega
  unfold inRuns
  refine List.countP_pos_iff.mpr ⟨(events es)[es.length - 1], List.getElem_mem h0, ?_⟩
  have hd : List.drop (es.length - 1 + 1) es = [] := List.drop_of_length_le (by omega)
  simp [events, List.getElem_mapIdx, Schedule.nextOrient, hd]

/-- Source runs plus destination runs are the local runs (`EventsProofs`). -/
theorem out_add_in [Fintype ι] (es : List (Algebra.Edge ι)) (hv : ∀ e ∈ es, e.Valid) :
    outRuns es + inRuns es = ∑ S, Schedule.runs es S :=
  EventsProofs.starts_add_ends_proof es hv

end Generic

/-! ## The three passes -/

/-- Outgoing runs over the three passes. -/
def nOut (m : ℕ) : ℕ :=
  outRuns (Schedule.upEdges m) + outRuns (Schedule.downEdges m) + outRuns (Schedule.upEdges m)
/-- Events over the three passes. -/
def nEv (m : ℕ) : ℕ :=
  (Schedule.upEdges m).length + (Schedule.downEdges m).length + (Schedule.upEdges m).length
/-- Incoming runs over the three passes. -/
def nIn (m : ℕ) : ℕ :=
  inRuns (Schedule.upEdges m) + inRuns (Schedule.downEdges m) + inRuns (Schedule.upEdges m)
/-- Accumulating events over the three passes. -/
def nAdd (m : ℕ) : ℕ :=
  addRuns (Schedule.upEdges m) + addRuns (Schedule.downEdges m) + addRuns (Schedule.upEdges m)

theorem downEdges_length (m : ℕ) : (Schedule.downEdges m).length = m * 2 ^ (m - 1) := by
  rw [Schedule.downEdges, List.length_map, List.length_reverse,
    ScheduleProofs.upEdges_length_proof]

theorem nEv_eq (m : ℕ) : nEv m = 3 * (m * 2 ^ (m - 1)) := by
  rw [nEv, downEdges_length, ScheduleProofs.upEdges_length_proof]; ring

theorem nAdd_le (m : ℕ) : nAdd m ≤ nEv m := by
  unfold nAdd nEv
  have := addRuns_le (Schedule.upEdges m)
  have := addRuns_le (Schedule.downEdges m)
  omega

theorem up_ne_nil (m : ℕ) (hm : 0 < m) : Schedule.upEdges m ≠ [] := by
  intro h
  have := ScheduleProofs.upEdges_length_proof (m := m)
  rw [h, List.length_nil] at this
  have : 0 < m * 2 ^ (m - 1) := Nat.mul_pos hm (Nat.two_pow_pos _)
  omega

theorem nOut_pos (m : ℕ) (hm : 0 < m) : 0 < nOut m := by
  have := outRuns_pos _ (up_ne_nil m hm); unfold nOut; omega

theorem nIn_pos (m : ℕ) (hm : 0 < m) : 0 < nIn m := by
  have := inRuns_pos _ (up_ne_nil m hm); unfold nIn; omega

theorem nEv_pos (m : ℕ) (hm : 0 < m) : 0 < nEv m := by
  rw [nEv_eq]; exact Nat.mul_pos (by norm_num) (Nat.mul_pos hm (Nat.two_pow_pos _))

/-- Runs over the three passes. -/
theorem nOut_add_nIn (m : ℕ) :
    nOut m + nIn m = 3 * ∑ S : Finset (Fin m), Schedule.runs (Schedule.upEdges m) S := by
  have h1 := out_add_in (Schedule.upEdges m) ScheduleProofs.upEdges_valid_proof
  have h2 := out_add_in (Schedule.downEdges m) ScheduleProofs.downEdges_valid_proof
  have h3 : ∑ S : Finset (Fin m), Schedule.runs (Schedule.downEdges m) S =
      ∑ S : Finset (Fin m), Schedule.runs (Schedule.upEdges m) S :=
    sum_congr rfl fun S _ => RunsProofs.runs_down_proof S
  unfold nOut nIn
  omega

/-! ## The pass bill in closed form -/

theorem sum_getElem?_elim {α : Type*} (l : List α) (g : α → ℕ) :
    ∑ i ∈ range l.length, (l[i]?).elim 0 g = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some]
    rw [ih, add_comm]

theorem sum_evBill {ι : Type*} (n P M A F : ℕ) (l : List (Event ι)) :
    (l.map (LoopProofs.evBill n P M A F)).sum =
      l.countP (·.srcStart) * (P + 100 * (n + 1)) + l.length * (M + 100 * (n + 1) + 1000) +
        l.countP (fun e => !e.dstStart) * A + l.countP (·.dstEnd) * (F + 100 * (n + 1)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons, ih]
    unfold LoopProofs.evBill LoopProofs.eventWork'
    cases x.srcStart <;> cases x.dstStart <;> cases x.dstEnd <;> simp <;> ring

/-- **A pass bill, closed form.** -/
theorem passBill_eq {n : ℕ} (P M A F : ℕ) (es : List (Algebra.Edge (Fin n))) :
    BankSem.passBill P M A F es =
      8 + es.length + outRuns es * (P + 100 * (2 ^ n + 1)) +
        es.length * (M + 100 * (2 ^ n + 1) + 1000) + addRuns es * A +
        inRuns es * (F + 100 * (2 ^ n + 1)) := by
  unfold BankSem.passBill
  rw [Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range es.length, LoopProofs.passW P M A F es i =
      ((events es).map (LoopProofs.evBill (2 ^ n) P M A F)).sum := by
    rw [← sum_getElem?_elim, events_length]; rfl
  rw [e1, sum_evBill, events_length]
  unfold outRuns addRuns inRuns
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  ring

/-- **Splitting a pass bill** into the bill at the ordinary works and the callback prices. -/
theorem passBill_split {n : ℕ} (P M A F P' M' F' : ℕ) (es : List (Algebra.Edge (Fin n))) :
    BankSem.passBill (P + P') (M + M') A (F + F') es =
      BankSem.passBill P M A F es + outRuns es * P' + es.length * M' + inRuns es * F' := by
  rw [passBill_eq, passBill_eq]; ring

/-! ## The stage lists and works at width `k` -/

/-- Source calls of one `prep` (ingress tree, then source endpoints). -/
def srcCalls (k : ℕ) : List ℕ := EdgeRAM.srcCalls (banks k) (m k) (f k) (t k)
/-- Calls of one `mix` (the charged contracts of every group). -/
def edgeCalls (k : ℕ) : List ℕ := EdgeRAM.edgeCalls (S := shape k) (m k) (f k)
/-- Destination calls of one `fin` (destination endpoints, then the egress tree). -/
def dstCalls (k : ℕ) : List ℕ := EdgeRAM.dstCalls (banks k) (m k) (f k) (t k)
/-- The sentinel widths (quoted by the value proofs only). -/
def sentinels (k : ℕ) : List ℕ := Multiscale.Shape.sentinelCallbacks (banks k) (f k)

def prepW (k : ℕ) : ℕ := EdgeRAM.prepWork (banks k) (m k) (f k) (t k)
def mixW (k : ℕ) : ℕ := EdgeRAM.mixWork (banks k) (m k) (f k) (t k)
def addW (k : ℕ) : ℕ := EdgeRAM.addWork (banks k) (m k) (f k) (t k)
def finW (k : ℕ) : ℕ := EdgeRAM.finWork (banks k) (m k) (f k) (t k)

/-- **The callback list of one bank.** -/
def bankCalls (k : ℕ) : List ℕ :=
  Design.bankCalls (nOut (m k)) (nEv (m k)) (nIn (m k)) (srcCalls k) (edgeCalls k) (dstCalls k) ++
    sentinels k

/-- **The ordinary work of one bank**: the bank skeleton plus the three passes at the ordinary
stage works. -/
def bankOrd (k : ℕ) : ℕ :=
  BankRAM.bankWork (W k) (2 ^ m k) (2 ^ low k) (e k) (BankRAM.zeroWork Edge.Cache)
      (BankRAM.zeroWork Edge.Acc) +
    BankSem.passBill (prepW k) (mixW k) (addW k) (finW k) (Schedule.upEdges (m k)) +
    BankSem.passBill (prepW k) (mixW k) (addW k) (finW k) (Schedule.downEdges (m k)) +
    BankSem.passBill (prepW k) (mixW k) (addW k) (finW k) (Schedule.upEdges (m k))

theorem zeroWork_cache : BankRAM.zeroWork Edge.Cache = 11 := rfl
theorem zeroWork_acc : BankRAM.zeroWork Edge.Acc = 11 := rfl

/-- `bankOrd` over the run counts. -/
theorem bankOrd_eq (k : ℕ) :
    bankOrd k = BankRAM.bankWork (W k) (2 ^ m k) (2 ^ low k) (e k) 11 11 + 24 + nEv (m k) +
      nOut (m k) * (prepW k + 100 * (2 ^ m k + 1)) +
      nEv (m k) * (mixW k + 100 * (2 ^ m k + 1) + 1000) + nAdd (m k) * addW k +
      nIn (m k) * (finW k + 100 * (2 ^ m k + 1)) := by
  unfold bankOrd nOut nEv nIn nAdd
  simp only [zeroWork_cache, passBill_eq]
  ring

theorem price_append (pr : ℕ → ℕ) (x y : List ℕ) : price pr (x ++ y) = price pr x + price pr y := by
  simp [price]

theorem price_flatten_replicate (pr : ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    price pr (List.replicate n l).flatten = n * price pr l := by
  induction n with
  | zero => simp [price]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, price_append, ih]; ring

theorem price_designCalls (pr : ℕ → ℕ) (nO nE nI : ℕ) (sc ec dc : List ℕ) :
    price pr (Design.bankCalls nO nE nI sc ec dc) =
      nO * price pr sc + nE * price pr ec + nI * price pr dc := by
  unfold Design.bankCalls
  rw [price_append, price_append, price_flatten_replicate, price_flatten_replicate,
    price_flatten_replicate]

/-- **The price of the bank list.** -/
theorem price_bankCalls (pr : ℕ → ℕ) (k : ℕ) :
    price pr (bankCalls k) =
      nOut (m k) * price pr (srcCalls k) + nEv (m k) * price pr (edgeCalls k) +
        nIn (m k) * price pr (dstCalls k) + price pr (sentinels k) := by
  unfold bankCalls
  rw [price_append, price_designCalls]

theorem mem_designCalls {nO nE nI : ℕ} {sc ec dc : List ℕ} {u : ℕ} :
    u ∈ Design.bankCalls nO nE nI sc ec dc ↔
      (0 < nO ∧ u ∈ sc) ∨ (0 < nE ∧ u ∈ ec) ∨ (0 < nI ∧ u ∈ dc) := by
  unfold Design.bankCalls
  simp only [List.mem_append, List.mem_flatten, List.mem_replicate]
  constructor
  · rintro ((⟨l, ⟨h0, hl⟩, h⟩ | ⟨l, ⟨h0, hl⟩, h⟩) | ⟨l, ⟨h0, hl⟩, h⟩)
    · subst hl; exact Or.inl ⟨Nat.pos_of_ne_zero h0, h⟩
    · subst hl; exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h0, h⟩)
    · subst hl; exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h0, h⟩)
  · rintro (⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩)
    · exact Or.inl (Or.inl ⟨sc, ⟨h0.ne', rfl⟩, h⟩)
    · exact Or.inl (Or.inr ⟨ec, ⟨h0.ne', rfl⟩, h⟩)
    · exact Or.inr ⟨dc, ⟨h0.ne', rfl⟩, h⟩

/-- The widths of the bank list. -/
theorem mem_bankCalls {k u : ℕ} :
    u ∈ bankCalls k ↔ (0 < nOut (m k) ∧ u ∈ srcCalls k) ∨ (0 < nEv (m k) ∧ u ∈ edgeCalls k) ∨
      (0 < nIn (m k) ∧ u ∈ dstCalls k) ∨ u ∈ sentinels k := by
  unfold bankCalls
  rw [List.mem_append, mem_designCalls]
  constructor
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h

/-- Every width of `EdgeRAM.allCalls` is in the bank list. -/
theorem allCalls_sub (k : ℕ) {u : ℕ}
    (hu : u ∈ EdgeRAM.allCalls (banks k) (m k) (f k) (t k)) : u ∈ bankCalls k := by
  have hm := m_pos k
  unfold EdgeRAM.allCalls at hu
  simp only [List.mem_append] at hu
  rw [mem_bankCalls]
  rcases hu with ((h | h) | h) | h
  · exact Or.inl ⟨nOut_pos _ hm, h⟩
  · exact Or.inr (Or.inl ⟨nEv_pos _ hm, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨nIn_pos _ hm, h⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The bill splits** into `bankOrd` and the callback part (without the sentinels). -/
theorem bill_split (pr : ℕ → ℕ) (k : ℕ) :
    BankRAM.bankWork (W k) (2 ^ m k) (2 ^ low k) (e k) (BankRAM.zeroWork Edge.Cache)
        (BankRAM.zeroWork Edge.Acc) +
      BankSem.passBill (prepW k + price pr (srcCalls k)) (mixW k + price pr (edgeCalls k)) (addW k)
        (finW k + price pr (dstCalls k)) (Schedule.upEdges (m k)) +
      BankSem.passBill (prepW k + price pr (srcCalls k)) (mixW k + price pr (edgeCalls k)) (addW k)
        (finW k + price pr (dstCalls k)) (Schedule.downEdges (m k)) +
      BankSem.passBill (prepW k + price pr (srcCalls k)) (mixW k + price pr (edgeCalls k)) (addW k)
        (finW k + price pr (dstCalls k)) (Schedule.upEdges (m k)) + price pr (sentinels k) =
    bankOrd k + price pr (bankCalls k) := by
  rw [price_bankCalls, passBill_split, passBill_split]
  unfold bankOrd nOut nEv nIn
  ring

end
end Cube.BankBill


