-- Prove2me | solution 1 for Tile.Construction.Platform.PointwiseUniversalReduction.relative_extension
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:36:34.739205+00:00
-- url     : https://prove2.me/submissions/dea08444-5c5d-4334-afae-c03f0ed0f927

import Definitions.hex_d1.hex_0b.Def_Tile_Construction_Tower_DecoratedCommit
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_e4.hex_a6.Thm_Tile_Construction_Passes_Tdm_StationRegistration_NativeReceiver_star_station
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Theorems.hex_86.hex_76.Thm_Tile_Construction_Return_EntryRecipeCover_entryRecipeCover
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
import Theorems.hex_3b.hex_cc.Thm_Tile_Construction_Travel_TrvRouteAdmitted_star_role
import Theorems.hex_ca.hex_80.Thm_Tile_Construction_Travel_SourceRegistrationTotal_sourceRegistration_of_trv
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_a7.hex_a7.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_f_lo3
import Theorems.hex_5d.hex_8b.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_N_lo3_ne
import Theorems.hex_f1.hex_36.Thm_Tile_Construction_Passes_Tdn_Lo3NonF_nonF_lo3_zm
import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Definitions.hex_85.hex_aa.Def_Tile_Construction_Tower_RecordsOnOrderedHistory
import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Theorems.hex_0b.hex_b1.Thm_Tile_Construction_Passes_Out_OutgoingStationChain_route_station_writer
import Definitions.hex_20.hex_ce.Def_Tile_Construction_Travel_StripWriters
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.ATAM.Transitivity
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaDovetail

variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

namespace Cursor

end Cursor

theorem leftIndex_le_succ (n : ℕ) :
    (cursor S left right n).leftIndex ≤
      (cursor S left right (n + 1)).leftIndex := by
  rcases cursor_index_cases S left right n with hleft | hright
  · rw [hleft.1]
    exact Nat.le_succ _
  · rw [hright.1]

/-- Both source indices are globally monotone. -/
theorem leftIndex_mono : Monotone
    (fun n => (cursor S left right n).leftIndex) :=
  monotone_nat_of_le_succ (leftIndex_le_succ S left right)

end OmegaDovetail

end System

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem tile_injective (j : Fin 4) : Function.Injective (tile j) := by
  intro s t h
  funext d
  have hd := congrFun h ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)) d)
  simp only [tile, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (label_injective j) hd

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

attribute [local irreducible] stockG

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The final gate is reached from directly below, before its upward exit. -/
theorem final_suffix (ph : Nat) :
    ∃ pre, points ph true false true =
      pre ++ [(45,depositOffset ph+4,-1),(45,depositOffset ph+4,0)] := by
  rw [points,polyline_cleanCorners]
  have hy : depositOffset ph + 1 + 3 = depositOffset ph + 4 := by omega
  dsimp [corners,repairedExcursionCorners,excursionCorners,translate]
  simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  simp only [translate,polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
  norm_num [axisSegment]
  simp only [show List.range 6 = List.range 5 ++ [5] from List.range_succ,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  norm_num
  simp only [← List.cons_append,← List.append_assoc]
  simp only [hy]
  exact ⟨_,rfl⟩

theorem final_boundary_faces_distinct (ph : Nat) :
    toward (45,depositOffset ph+4,0) (45,depositOffset ph+4,-1) ≠
      Tile.Checker.TreeStock.zp := by
  have hm : depositOffset ph+4 ≠ depositOffset ph+4-1 := by omega
  simp [toward,hm,Tile.Checker.TreeStock.zm,Tile.Checker.TreeStock.zp]

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem tailPiece_cons : tailPiece = ((0, 2, 1), .role (.tailRest 0)) :: tailPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh (c c' : Pt) (k k' : ℕ) :
    c + sh k = c' + sh k' ↔ c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2 = c'.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

/-- Two segment cells at shifts `k > j` never meet: the bands overlap only in
the fork/west corner of `k` (`y, z = 8, 5`) and the lower-path corner of `j`
(never `8, 5`). -/
theorem seg_sep {ph ph' : Phase} {c c' : Pt} (hc : c ∈ segC ph) (hc' : c' ∈ segC ph')
    {j k : ℕ} (hjk : j < k) : c + sh k ≠ c' + sh j := by
  intro h
  rw [eq_add_sh] at h
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨b1', b2', -, b4'⟩ := (seg_geom ph').2.1 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have e1 := b3 (by omega)
  exact b4' (by omega) (h.2 ▸ e1)

/-- A segment cell at shift `k ≥ 1` never meets a head cell. -/
theorem seg_head_sep {ph : Phase} {c h : Pt} (hc : c ∈ segC ph) (hh : h ∈ headC)
    {k : ℕ} (hk : 1 ≤ k) : c + sh k ≠ h + sh 0 := by
  intro he
  rw [eq_add_sh] at he
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  exact h3 (he.2 ▸ b3 (by omega))

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

theorem segsC_nodup : ∀ k, (segsC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [segsC]
    refine (nodup_shift _ _ (seg_geom .middle).1).append (segsC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he

theorem cellsM_nodup (m : ℕ) : (cellsM m).Nodup := by
  have hT := nodup_shift _ (sh (m + 1)) tail_geom.1
  have hF := nodup_shift _ (sh (m + 1)) (seg_geom .first).1
  have hH := nodup_shift _ (sh 0) head_geom.1
  have hSH : (segsC m ++ headC.map (· + sh 0)).Nodup := by
    refine (segsC_nodup m).append hH ?_
    intro a ha hb
    obtain ⟨j, hj, -, c, hc, rfl⟩ := mem_segsC ha
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    exact seg_head_sep hc hh hj he.symm
  have hFSH : ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0))).Nodup := by
    refine hF.append hSH ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
      exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he
    · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
      exact seg_head_sep hc hh (by omega) he.symm
  refine hT.append hFSH ?_
  intro a ha hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    have := add_right_cancel he
    subst this
    exact tail_geom.2.2.2.2 c hc ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    rw [eq_add_sh] at he
    obtain ⟨-, b2, -⟩ := (seg_geom .middle).2.1 c' hc'
    have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
    push_cast at he
    omega
  · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    rw [eq_add_sh] at he
    obtain ⟨-, h2, -⟩ := head_geom.2.1 h hh
    push_cast at he
    omega

/-- A segment cell at shift `k ≥ 1` is no blocker. -/
theorem seg_not_blocker {ph : Phase} {c : Pt} (hc : c ∈ segC ph) (m k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m + 1) (hfirst : k = m + 1 → ph = .first) : c + sh k ∉ blockersL m := by
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℤ) ≤ m + 1 := by exact_mod_cast hkm
  simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
    not_exists, not_and]
  refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
  · rw [eq_add_sh] at he
    push_cast at he
    have hkm1 : k = m + 1 := by omega
    have hc0 : c = (0, 2, 0) := Prod.ext (by simp; omega) he.2
    subst hc0
    exact (seg_geom ph).2.2.2 (hfirst hkm1 ▸ hc)
  · rw [eq_add_sh] at he
    push_cast at he
    have := b3 (by omega)
    rw [this] at he
    simp at he
  · rw [eq_add_sh] at he
    push_cast at he
    have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
    by_cases hjk : (j : ℤ) + 1 = k
    · have hc0 : c = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact (seg_geom ph).2.2.1 hc
    · have := b3 (by omega)
      rw [this] at he
      simp at he

theorem cellsM_off (m : ℕ) : ∀ c ∈ cellsM m, c ∉ blockersL m := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · exact tail_geom.2.2.1 (add_right_cancel he ▸ ht)
    · rw [eq_add_sh] at he; push_cast at he; omega
    · rw [eq_add_sh] at he
      push_cast at he
      have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
      have hjm : (j : ℤ) = m := by omega
      have hc0 : t = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact tail_geom.2.2.2.1 ht
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact seg_not_blocker hc0 m (m + 1) (by omega) le_rfl (fun _ => rfl)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_segsC hc
    exact seg_not_blocker hc0 m j hj1 (by omega) (fun h => by omega)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · rw [eq_add_sh] at he; push_cast at he; omega
    · exact head_geom.2.2 (add_right_cancel he ▸ hh)
    · rw [eq_add_sh] at he; push_cast at he; omega

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

/-- The exit of the route carries the key's launch on `zm`. -/
theorem exit_launch (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    relabel (portSpell p k) luTile Tile.Construction.Family.SelectKeyedRoute.zm =
        some (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  simp [relabel, luTile, portSpell, portRL, spellRL]

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

/-- **Route → next TRAVEL pass, spelled**: the keys `contD/T`, `nextD/T`
launch exactly the `zm` label of the next pass's reader LU at the header state
`initial μ`, parity `p.flip`. -/
theorem route_launch_trv (p : Parity) (k : Key) (μ : Mode) (hk : receiver k = .trv μ)
    (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p.flip (initial μ) b .lu zm =
      some (nextLaunch p k) := by
  cases k <;> simp [receiver] at hk <;> subst hk <;>
    simp [Tile.Construction.Travel.TrvReader.readerTile, nextLaunch, trvLaunch]

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

theorem head?_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) {y : Move}
    (h : (g ⟨0, hn⟩).head? = some y) : ((List.finRange n).flatMap g).head? = some y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons]
  have h0 : (⟨0, hn⟩ : Fin (m+1)) = 0 := Fin.ext (by simp)
  rw [h0] at h
  exact head?_append_of h

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

/-- The last move of a chain `X ++ [m]` bonds to `m`. -/
theorem BondChain.last_bonds (m : SMove) : ∀ (xs : List SMove) (a : SMove),
    BondChain (xs ++ [m]) → xs.getLast? = some a → Bonds a m
  | [], _, _, h => by cases h
  | [x], a, h, ha => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      exact h.1
  | x :: y :: rest, a, h, ha => by
      rw [List.getLast?_cons_cons] at ha
      exact BondChain.last_bonds m (y :: rest) a h.2 ha

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

/-- A good step of a reference system is a positive bond of its glue. -/
theorem goodStep_bond {B : Finset (Position 3)} {pred : Position 3} {a b : PhysicalMove 3 L}
    (h : GoodStep S B pred a b) :
    ∃ e : Direction 3, nbr a.1 e = b.1 ∧ 0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨e, hpos, hrecv, -⟩ := h
  refine ⟨e, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 e := by
    rw [hrecv]; exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- **A good route of a reference system is a bond chain through any move map.** -/
theorem goodRoute_bondChain (F : MoveMap S.glue) {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → BondChain (ms.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
      obtain ⟨e, hpos, hb⟩ := goodStep_bond S h.1
      exact ⟨F.bonds a b e hpos hb, goodRoute_bondChain F a.1 (b :: rest) h.2⟩

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

/-- **The TRAVEL launch label is the TDN launch label**, every pass. -/
theorem tdnLaunch_eq_lo (q : Tile.Construction.Travel.J.Parity) (j : Pass) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch q (j.val + 1) =
        Tile.Construction.Passes.Tdn.Core.lo j (parB q) 3 := by
  cases q <;> fin_cases j <;> decide

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The final two source points determine the incoming face without
searching a rendered path. -/
theorem last_geometry (a : Params) (pre : List Pt) (u v : Pt)
    (hx : newPoints a = pre ++ [u,v]) :
    point (newPoints a) (lastIndex a) = v ∧
    prior (newPoints a) Tile.Construction.Passes.Delay.DepositRepairGeometry.producer
        (lastIndex a) = u := by
  have hlen : (newPoints a).length = pre.length+2 := by simp [hx]
  have hi : (lastIndex a).val = pre.length+1 := by dsimp [lastIndex]; omega
  constructor
  · simp [point,hx,hi,List.getElem_append]
  · simp [prior,point,hx,hi,List.getElem_append]

/-- The final declared boundary output survives the serial input priority. -/
theorem newTile_last_output (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (hne : newInputFace a (lastIndex a) ≠ d) :
    newTile a j (lastIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j d) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  have hlast : ¬ (lastIndex a).val+1 < (newPoints a).length := by
    dsimp [lastIndex]
    omega
  have hraw : newTaggedTile a (lastIndex a) d =
      some (Tile.Construction.Family.F0DelayTagged.taggedSpell l) := by
    simp only [newTaggedTile,serialPort,if_neg hne.symm,newOutput,dif_neg hlast,
      hf,Option.map_some,ite_true]
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,hraw,Option.map_some]
  rfl

theorem final_last_geometry (a : Params) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    point (newPoints a) (lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) ∧
    newInputFace a (lastIndex a) ≠ zp := by
  obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.DepositRepairGeometry.final_suffix ph
  have hx : newPoints a = pre ++
      [(45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,-1),
       (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.final_boundary_faces_distinct ph

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

end Tile.Construction.Passes.Delay.DepositRepairContacts



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

theorem recvR_inPort (π : Port) (r : Role) (h : recvR π = .role r) : π = inPort r := by
  cases π with
  | tailEdge i => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | tailFork => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetLower ph => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | lowerEdge ph i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetWestIn => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | westEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetArrive => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetUpper => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | headEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | launch => simp [recvR] at h

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem role_oriented (p : Parity) (k : Key) (r : Role) : Oriented (roleTile p k r) (inR r) := by
  constructor
  · intro L h
    rw [role_in] at h
    cases h
    exact Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  · intro e L h he
    simp only [roleTile, relabel] at h
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e π hπ with ⟨hr, hd⟩ | hd
    · exact absurd (by rw [hd, recvR_inPort π r hr.symm]; rfl) he
    · refine Or.inr (Or.inl ⟨p, k, π, rfl, ?_⟩)
      rw [hd, Direction.opposite_opposite]

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

theorem tail0_oriented (p : Parity) (k : Key) : Oriented (tail0Tile p k) ym := by
  constructor
  · intro L h
    rw [tail0_ym] at h
    cases h
    exact Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  · intro e L h he
    simp only [tail0Tile, relabel, tail0RL] at h
    split_ifs at h with h1 h2
    · exact absurd h1 he
    · subst h2
      cases h
      refine Or.inr (Or.inl ⟨p, k, .tailEdge 0, rfl, rfl⟩)
    · cases h

/-- Every entry of the fixed reference pieces is a role (one kernel check). -/
theorem pieces_roles_check :
    (pieces.all fun y => match y.2 with | .role _ => true | _ => false) = true := by
  decide +kernel

theorem pieces_role (y : Tile.Construction.Passes.Out.BtermLiftJ.Pt × RT) (hy : y ∈ pieces) : ∃ r,
    y.2 = .role r := by
  have := List.all_eq_true.mp pieces_roles_check y hy
  rcases hr : y.2 with r | _ | _
  · exact ⟨r, rfl⟩
  all_goals (rw [hr] at this; cases this)

theorem segsM_mem (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ segsM m) :
    ∃ y ∈ segPiece .middle, ∃ s, x = toMove s y := by
  induction m with
  | zero => simp [segsM] at hx
  | succ m ih =>
    simp only [segsM, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact ⟨y, hy, _, rfl⟩
    · exact ih hx

theorem bodyM_role (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ bodyM m) :
    ∃ r, x.2 = sourceFaces r := by
  have key : ∀ y ∈ pieces, ∀ s, ∃ r, (toMove s y).2 = sourceFaces r := by
    intro y hy s
    obtain ⟨r, hr⟩ := pieces_role y hy
    exact ⟨r, by simp only [toMove, hr, tileOf]⟩
  simp only [bodyM, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx | ⟨y, hy, rfl⟩
  · exact key y (by simp [pieces, hy]) _
  · exact key y (by simp [pieces, hy]) _
  · obtain ⟨y, hy, s, rfl⟩ := segsM_mem m x hx
    exact key y (by simp [pieces, hy]) s
  · exact key y (by simp [pieces, hy]) _

theorem roleTile_eq (p : Parity) (k : Key) (r : Role) :
    relabel (spellRL p k) (relabel portRL (sourceFaces r)) = roleTile p k r := by
  rw [relabel_relabel]
  rfl

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Travel.TrvNoninitialReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvNoninitialReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Positive-index moves of an original TRAVEL keyed route project to the same
actual `bodyM` occurrence and its original role, preserving the rendered tile. -/
theorem trv_route_noninitial
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key)
    (m i : Nat) (hi : 0 < i) (move : PhysicalMove 3 String)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]? = some move) :
    ∃ (bodyMove : PhysicalMove 3 Tile.Construction.Family.SelectKeyedRoute.Port)
      (r : Tile.Construction.Family.SelectKeyedRoute.Role),
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i - 1]? = some bodyMove ∧
      bodyMove.2 = Tile.Construction.Family.SelectKeyedRoute.sourceFaces r ∧
      move = (bodyMove.1, Tile.Construction.Travel.TrvComponentOrient.roleTile p k r) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.map_map,
    Function.comp_def, List.getElem?_cons_succ] at current
  rw [List.getElem?_map] at current
  obtain ⟨bodyMove, hbody, hmove⟩ := Option.map_eq_some_iff.mp current
  have hmem : bodyMove ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m :=
      List.mem_of_getElem? hbody
  obtain ⟨r, hr⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m bodyMove hmem
  refine ⟨bodyMove, r, ?_, hr, ?_⟩
  · simpa using hbody
  · rw [← hmove]
    simp only [Tile.Construction.Passes.Lift.Lift1J.relabelMove]
    rw [hr, Tile.Construction.Travel.TrvComponentOrient.roleTile_eq]

end Tile.Construction.Travel.TrvNoninitialReceiver



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

/-- **A bond between two oriented tiles off the first input face is on the second input face.** -/
theorem pair {R : String → Direction 3 → Prop} (hR : Functional R) {T U : PhysicalTile 3 String}
    {i i' : Direction 3} (hT : OrientedBy R T i) (hU : OrientedBy R U i') (e : Direction 3)
    (L : String) (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' := by
  by_contra hne
  have r1 := hT.2 e L h1 he
  have r2 := hU.2 e.opposite L h2 hne
  rw [Direction.opposite_opposite] at r2
  exact Direction.opposite_ne_self e (hR _ _ _ r1 r2)

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel relabel_relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN allShapesN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem spellGM_tag (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) : spellGM jm μ (tag j p b l) = spellM jm μ p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end Tile.Construction.Passes.Tdm.StationParents



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Passes.Cbp.FupLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupLaunch

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Passes.Fup.Contact

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The two faces of the source cell `head 50`. -/
theorem head50_faces : ∀ d : Direction 3,
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  decide

attribute [local irreducible] E N starInventory

end Tile.Construction.Passes.Cbp.FupLaunch



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Dispatch.Anchor
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Anchor

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece PieceJoin)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The owner of a dispatch occurrence is its root's sender. -/
theorem owner_eq (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    r.owner = r.source.root.word.sender := by
  rcases r with ⟨ref,parent,source,index,choice,ce⟩
  cases source <;> rfl

end Tile.Construction.Dispatch.Anchor



end

end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

@[simp] theorem toBool_flip (p : Parity) : p.flip.toBool = !p.toBool := by
  cases p <;> rfl

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Tower.FrozenBirth
section

set_option autoImplicit false

namespace Tile.Construction.Tower.FrozenBirth

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.BindingReindex

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Event

variable {seed : RawAssembly 3 (GluePort String)}
  {e e' : Nat → Option (Position 3 × TileType 3 (GluePort String))}
  (hm : ∀ n v, e n = some v → e' n = some v)

include hm

end Event

section Hist

variable {X Y : (simulator code hcode hseed).State}
  {O : SourceHistory code hcode hseed X} {J : SourceHistory code hcode hseed Y}
  (hmono : ∀ n v, O.lookup n = some v → J.lookup n = some v)

variable {x : O.NonseedOccurrence} {y : J.NonseedOccurrence} (hrank : J.rank y = O.rank x)

end Hist

section Prefix

variable {G : (simulator code hcode hseed).State} {ps : List (simulator code hcode hseed).Placement}
  (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
  (p : (simulator code hcode hseed).Placement)
  (enabled : (simulator code hcode hseed).CanAttach G p.position p.tile)

variable {run p enabled} (raw0 : RawSkeleton (oldH run)) (anc0 : AuthenticatedAncestry raw0)
  (mat0 : AuthenticatedMaterials anc0)

variable {raw0}

variable (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
  (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
  (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed)

variable (roots0 : DecoderRootOwnership (oldH run) anc0.registration)
  (clean : CleanAndRootOwnership code hcode hseed)

end Prefix

/-- **FrozenFiniteBirth from the corrected tower** (the source analysis §2.2, the exact contract
`Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth`): from the three step items of the
corrected tower — `SourceRegistration`, the setting-B sender Commit `SenderCommitB`, and the
prior-relative `MaterialStep`. -/
theorem frozenFiniteBirth_of (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode
    hseed)
    (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
    (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth code hcode hseed clean := by
  intro G c ps run heq p enabled
  obtain ⟨H, raw0, anc0, mat0, roots0⟩ := c
  change H = _ at heq
  subst heq
  refine ⟨rawJ raw0, ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat,
    matJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat,
    emb (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat roots0 clean, ?_, ?_⟩
  · rfl
  · intro x
    exact regJ_iota (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat x

end

end Tile.Construction.Tower.FrozenBirth



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem BackedBelow.trans {o o' : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : BackedBelow raw o w) (hanc : Anc raw o o') : BackedBelow raw o' w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx, hlt⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx.trans hanc, lt_of_lt_of_le hlt (anc_rank_le hanc)⟩

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Tower.RecordsOnOrderedHistory
section

set_option autoImplicit false

namespace Tile.Construction.Tower.RecordsOnOrderedHistory

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.PullbackMaterials

open Tile.Construction.Tower.FrozenBirthContract Tile.Construction.Tower.RecordChain

open Tile.Construction.Tower.RecordChainFacts

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Congr

variable {X Y : (simulator code hcode hseed).State}
  {H : SourceHistory code hcode hseed X} {H' : SourceHistory code hcode hseed Y}
  {raw : RawSkeleton H} {raw' : RawSkeleton H'}
  {anc : AuthenticatedAncestry raw} {anc' : AuthenticatedAncestry raw'}
  {f : ℕ → ℕ} {occ1 occ2 : H.NonseedOccurrence → H'.NonseedOccurrence}

end Congr

section Glue

variable (clean : CleanAndRootOwnership code hcode hseed)
  (birth : FrozenFiniteBirth code hcode hseed clean)
  {G X : (simulator code hcode hseed).State} {c : SourceCertificate code hcode hseed G}
  (T : OrderedTarget code hcode hseed c X)

end Glue

/-- the source analysis §5.3, `recordsOnOrderedHistory`: records on a physical ordered
target history extending the given certificate, from the frozen one-birth export. -/
theorem recordsOnOrderedHistory (clean : CleanAndRootOwnership code hcode hseed)
    (birth : FrozenFiniteBirth code hcode hseed clean)
    {G X : (simulator code hcode hseed).State} (c : SourceCertificate code hcode hseed G)
    (J : SourceHistory code hcode hseed X)
    (h : c.history.Embedding J)
    (io : c.history.NonseedOccurrence → J.NonseedOccurrence)
    (hrank : ∀ o, J.rank (io o) = h.rankMap (c.history.rank o))
    (hnode : ∀ o, J.placement (io o) = c.history.placement o)
    (horder : ∀ a b, c.history.rank a < c.history.rank b →
      J.rank (io a) < J.rank (io b)) :
    ∃ (raw : RawSkeleton J) (anc : AuthenticatedAncestry raw)
      (mat : SourceMaterial.AuthenticatedMaterials anc),
      ∃ e : SourceEmbedding c (packSource clean J raw anc mat),
        e.history.rankMap = h.rankMap ∧
        (∀ o, e.occurrence o = io o) ∧
        (∀ o, (anc.registration (io o)).source =
          AuthSource.reindex h.rankMap (c.ancestry.registration o).source) := by
  let T : OrderedTarget code hcode hseed c X := ⟨J,h,io,hrank,hnode,horder⟩
  exact ⟨_,_,_,gluedEmbedding clean birth T,rfl,fun _ => rfl,glued_source clean birth T⟩

end

end Tile.Construction.Tower.RecordsOnOrderedHistory



end

-- source: Tile.Construction.Tower.DecoratedCommit
section

set_option autoImplicit false

namespace Tile.Construction.Tower.DecoratedCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

variable {raw : RawSkeleton history}

theorem ancBacked_of_backedBelow {child : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) (h : BackedBelow raw child w) :
    AncBacked raw (decoratedCommit_of_backedBelow w h).1 := by
  intro cell hc
  apply h cell
  unfold ExactDecoderWitness.ContainsCell at hc
  rw [(decoratedCommit_of_backedBelow w h).2.2] at hc
  exact hc

end

end Tile.Construction.Tower.DecoratedCommit



end

-- source: Tile.Construction.Return.OrderedMerge
section

set_option autoImplicit false

namespace Tile.Construction.Return.OrderedMerge

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem OrderedExt.refl {G : (simulator code hcode hseed).State}
    (H : SourceHistory code hcode hseed G) : OrderedExt H H :=
  ⟨id,fun _ => rfl,fun _ _ h => h⟩

theorem OrderedExt.trans {G Y X : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed G} {K : SourceHistory code hcode hseed Y}
    {J : SourceHistory code hcode hseed X} (h1 : OrderedExt H K) (h2 : OrderedExt K J) :
    OrderedExt H J := by
  obtain ⟨i1,n1,o1⟩ := h1
  obtain ⟨i2,n2,o2⟩ := h2
  exact ⟨i2 ∘ i1,fun o => (n2 (i1 o)).trans (n1 o),fun a b h => o2 _ _ (o1 a b h)⟩

/-- The lookup embedding of an order-preserving occurrence map. -/
theorem embedding_of_ext {G X : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed G} {J : SourceHistory code hcode hseed X}
    (hext : OrderedExt H J) :
    ∃ h : H.Embedding J, ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
      (∀ o, J.rank (io o) = h.rankMap (H.rank o)) ∧
      (∀ o, J.placement (io o) = H.placement o) ∧
      (∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)) := by
  obtain ⟨io,hnode,horder⟩ := hext
  let f : ℕ → ℕ := fun n =>
    if hn : ∃ o : H.NonseedOccurrence, H.rank o = n then J.rank (io (choose hn)) else 0
  have hf : ∀ o, f (H.rank o) = J.rank (io o) := by
    intro o
    have hn : ∃ o' : H.NonseedOccurrence, H.rank o' = H.rank o := ⟨o,rfl⟩
    change (if hn : ∃ o' : H.NonseedOccurrence, H.rank o' = H.rank o then
      J.rank (io (choose hn)) else 0) = _
    rw [dif_pos hn,Tile.Construction.Tower.KeptHistory.rank_injective' H (choose_spec hn)]
  refine ⟨⟨f,?_⟩,io,fun o => (hf o).symm,hnode,horder⟩
  intro n position tile hl
  obtain ⟨o,ho,hpos,htile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some H hl
  rw [← ho,hf o,SourceHistory.lookup_rank,hnode o,hpos,htile]

theorem stepFinite {G : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach G pl.position pl.tile) :
    OrderedExt (SourceHistory.finite ps run)
      (SourceHistory.finite (ps ++ [pl])
        (System.PlacementRun.snoc (simulator code hcode hseed) run (placement := pl) en rfl)) := by
  refine ⟨fun o => liftFin ps pl o,?_,?_⟩
  · intro o
    change Fin ps.length at o
    change (ps ++ [pl]).get (liftFin ps pl o) = ps.get o
    simp only [List.get_eq_getElem]
    exact List.getElem_append_left o.isLt
  · intro a b h
    exact h

/-- The relative trace of a run prepended by a finite run. -/
theorem prependTrace : ∀ {start mid : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement},
    (simulator code hcode hseed).PlacementRun start ps mid →
    ∀ (R : (simulator code hcode hseed).OmegaSequence mid)
      (TR : OmegaPlacementTrace (simulator code hcode hseed) R),
    ∃ (R' : (simulator code hcode hseed).OmegaSequence start)
      (TR' : OmegaPlacementTrace (simulator code hcode hseed) R'),
      R'.limitState (simulator code hcode hseed) = R.limitState (simulator code hcode hseed) ∧
      (∀ k (hk : k < ps.length), TR'.placement k = ps[k]) ∧
      ∀ k, TR'.placement (ps.length + k) = TR.placement k := by
  intro start mid ps run
  induction run with
  | nil state =>
    intro R TR
    refine ⟨R,TR,rfl,fun k hk => absurd hk (Nat.not_lt_zero _),fun k => ?_⟩
    simp only [List.length_nil,Nat.zero_add]
  | @cons before finish pl rest en tail ih =>
    intro R TR
    obtain ⟨R1,TR1,hlim,hpre,hpost⟩ := ih R TR
    let R' := R1.consStep (simulator code hcode hseed)
      ((simulator code hcode hseed).canAttach_oneStep before pl.position pl.tile en)
    let TR' : OmegaPlacementTrace (simulator code hcode hseed) R' := {
      placement := fun n => match n with
        | 0 => pl
        | n+1 => TR1.placement n
      enabled := fun n => match n with
        | 0 => en
        | n+1 => TR1.enabled n
      state_succ := fun n => match n with
        | 0 => R1.start
        | n+1 => TR1.state_succ n }
    refine ⟨R',TR',?_,?_,?_⟩
    · exact (R1.consStep_limitState (simulator code hcode hseed) _).trans hlim
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k < rest.length := by simpa using hk
        exact hpre k hk'
    · intro k
      have e : (pl :: rest).length + k = (rest.length + k) + 1 := by
        simp only [List.length_cons]; omega
      rw [e]
      exact hpost k

/-- One relative event after an omega old history: insert it after a finite
old prefix at which it is enabled. -/
theorem stepOmega0
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach (L.limitState (simulator code hcode hseed))
      pl.position pl.tile) :
    ∃ J : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState (L.limitState (simulator code hcode hseed))
          pl.position pl.tile en),
      OrderedExt (SourceHistory.omega L TL rfl) J := by
  obtain ⟨N,henabled⟩ := L.canAttach_eventually_of_limit (simulator code hcode hseed) en
  let P := L.patchedRun (simulator code hcode hseed) pl.position pl.tile en.2.1 N henabled
  have hne : ∀ k, (TL.placement (N+k)).position ≠ pl.position := by
    intro k heq
    have hval : (L.state (N+k+1)).1 (TL.placement (N+k)).position =
        some (TL.placement (N+k)).tile := by
      rw [TL.state_succ,System.attachState_val]
      exact Configuration.place_same _ _ _
    have hlim := L.stage_le_limitRaw (simulator code hcode hseed) (N+k+1) _ _ hval
    have hv : L.limitRaw (simulator code hcode hseed) pl.position = none := en.2.1
    rw [heq,hv] at hlim
    cases hlim
  have hsub : ∀ k, Configuration.IsSubconfiguration (L.state (N+k)).1
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k).1 := by
    intro k
    rw [OmegaSequence.patchedState_val]
    exact Configuration.isSubconfiguration_place (henabled (N+k) (Nat.le_add_right N k)).2.1
  have hen : ∀ k, (simulator code hcode hseed).CanAttach
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k)
      (TL.placement (N+k)).position (TL.placement (N+k)).tile := by
    intro k
    apply (TL.enabled (N+k)).mono (simulator code hcode hseed) (hsub k)
    unfold Configuration.Vacant
    rw [OmegaSequence.patchedState_val,Configuration.place_of_ne _ _ (hne k)]
    exact (TL.enabled (N+k)).2.1
  let TP : OmegaPlacementTrace (simulator code hcode hseed) P := {
    placement := fun k => TL.placement (N+k)
    enabled := hen
    state_succ := fun k => by
      apply Subtype.ext
      change (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled (k+1)).1 =
        ((simulator code hcode hseed).attachState
          (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k)
          (TL.placement (N+k)).position (TL.placement (N+k)).tile (hen k)).1
      rw [System.attachState_val,OmegaSequence.patchedState_val,OmegaSequence.patchedState_val]
      have h1 : (L.state (N+(k+1))).1 =
          (L.state (N+k)).1.place (TL.placement (N+k)).position (TL.placement (N+k)).tile := by
        rw [← Nat.add_assoc,TL.state_succ,System.attachState_val]
      rw [h1]
      exact Configuration.place_comm_of_ne _ _ _ (hne k) }
  have hrun : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      (TL.prefixPlacements N ++ [pl])
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled 0) :=
    (TL.prefixRun N).snoc (simulator code hcode hseed) (placement := pl) (henabled N (le_refl N))
        rfl
  obtain ⟨R',TR',hlim,hpre,hpost⟩ := prependTrace hrun P TP
  have hlim' : R'.limitState (simulator code hcode hseed) =
      (simulator code hcode hseed).attachState (L.limitState (simulator code hcode hseed))
        pl.position pl.tile en :=
    hlim.trans (L.patchedRun_limitState (simulator code hcode hseed) pl.position pl.tile en N
        henabled)
  have hlen : (TL.prefixPlacements N ++ [pl]).length = N+1 := by simp
  refine ⟨SourceHistory.omega R' TR' hlim',fun i => shiftAt N i,?_,?_⟩
  · intro i
    change ℕ at i
    change TR'.placement (shiftAt N i) = TL.placement i
    by_cases hi : i < N
    · rw [shiftAt,if_pos hi,hpre i (by rw [hlen]; omega),
        List.getElem_append_left (by simpa using hi)]
      simp [OmegaPlacementTrace.prefixPlacements]
    · rw [shiftAt,if_neg hi]
      have e : i + 1 = (TL.prefixPlacements N ++ [pl]).length + (i - N) := by
        rw [hlen]; omega
      rw [e,hpost]
      change TL.placement (N + (i - N)) = TL.placement i
      congr 1
      omega
  · intro a b h
    change ℕ at a b
    change a < b at h
    change shiftAt N a < shiftAt N b
    unfold shiftAt
    split_ifs <;> omega

theorem stepOmega {G : (simulator code hcode hseed).State}
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (hfin : L.limitState (simulator code hcode hseed) = G)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach G pl.position pl.tile) :
    ∃ J : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState G pl.position pl.tile en),
      OrderedExt (SourceHistory.omega L TL hfin) J := by
  subst hfin
  exact stepOmega0 L TL pl en

/-- A finite relative production after any old history. -/
theorem finiteRel : ∀ {G X : (simulator code hcode hseed).State}
    {qs : List (simulator code hcode hseed).Placement},
    (simulator code hcode hseed).PlacementRun G qs X →
    ∀ H : SourceHistory code hcode hseed G, ∃ J : SourceHistory code hcode hseed X,
        OrderedExt H J := by
  intro G X qs relRun
  induction relRun with
  | nil state => intro H; exact ⟨H,OrderedExt.refl H⟩
  | @cons before finish pl rest en tail ih =>
    intro H
    have step : ∃ K : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile en),
            OrderedExt H K := by
      cases H with
      | finite ps run => exact ⟨_,stepFinite run pl en⟩
      | omega L TL hfin => exact stepOmega L TL hfin pl en
    obtain ⟨K,hK⟩ := step
    obtain ⟨J,hJ⟩ := ih K
    exact ⟨J,hK.trans hJ⟩

/-- A finite old history followed by an omega relative production. -/
theorem finiteOmega {G X : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
    (R : (simulator code hcode hseed).OmegaSequence G)
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.finite ps run) J := by
  obtain ⟨R',TR',hlim,hpre,_⟩ := prependTrace run R (OmegaPlacementTrace.ofOmega R)
  refine ⟨SourceHistory.omega R' TR' (hlim.trans hR),fun o => (show Fin ps.length from o).val,?_,?_⟩
  · intro o
    change Fin ps.length at o
    change TR'.placement o.val = ps.get o
    rw [hpre _ o.isLt,List.get_eq_getElem]
  · intro a b h
    exact h

/-- Two placements into one configuration, the second at a vacant cell, with
the same result agree. -/
theorem place_eq_place {ι α : Type*} [DecidableEq ι] {A : Configuration ι α} {p q : ι}
    {s t : α} (hq : A q = none) (h : A.place p s = A.place q t) : p = q ∧ s = t := by
  have hpq : p = q := by
    by_contra hne
    have hq' := congrFun h q
    rw [Configuration.place_of_ne _ _ (Ne.symm hne),Configuration.place_same,hq] at hq'
    cases hq'
  subst hpq
  have hp := congrFun h p
  simp only [Configuration.place_same,Option.some.injEq] at hp
  exact ⟨rfl,hp⟩

section Dovetail

variable (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
  (R : (simulator code hcode hseed).OmegaSequence (L.limitState (simulator code hcode hseed)))

theorem leftTime_spec (i : ℕ) :
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i)).leftIndex = i ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i + 1)).leftIndex = i+1 ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i + 1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i)).rightIndex :=
  choose_spec (dovetail_left_step L R i)

theorem leftTime_strict {i j : ℕ} (h : i < j) : leftTime L R i < leftTime L R j := by
  by_contra hle
  have hle' : leftTime L R j ≤ leftTime L R i := Nat.le_of_not_lt hle
  have hm := OmegaDovetail.leftIndex_mono (simulator code hcode hseed) L R hle'
  simp only at hm
  rw [(leftTime_spec L R i).1,(leftTime_spec L R j).1] at hm
  omega

/-- The dovetail step at which the left cursor advances performs exactly the
old event. -/
theorem dovetail_node (TL : OmegaPlacementTrace (simulator code hcode hseed) L) (n i : ℕ)
    (h1 : (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex = i)
    (h2 : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex = i+1)
    (h3 : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).rightIndex) :
    (OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R)).placement n =
      TL.placement i := by
  have e1 := (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).raw_eq
  have e0 := (OmegaDovetail.cursor (simulator code hcode hseed) L R n).raw_eq
  rw [h2,h3] at e1
  rw [h1] at e0
  have hL : (L.state (i+1)).1 = (L.state i).1.place (TL.placement i).position
      (TL.placement i).tile := by
    rw [TL.state_succ,System.attachState_val]
  have hbase : L.limitRaw (simulator code hcode hseed) (TL.placement i).position ≠ none := by
    have hb := L.stage_le_limitRaw (simulator code hcode hseed) (i+1) (TL.placement i).position
      (TL.placement i).tile (by rw [hL]; exact Configuration.place_same _ _ _)
    rw [hb]
    exact Option.some_ne_none _
  rw [hL,Configuration.baseOverlay_place_approx _ _ _ _ hbase,← e0] at e1
  let TD := OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R)
  have hD : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).state.1 =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).state.1.place
        (TD.placement n).position (TD.placement n).tile := by
    have hs := congrArg Subtype.val (TD.state_succ n)
    rw [System.attachState_val] at hs
    exact hs
  have hvac : (OmegaDovetail.cursor (simulator code hcode hseed) L R n).state.1
      (TD.placement n).position = none := (TD.enabled n).2.1
  obtain ⟨hp,ht⟩ := place_eq_place hvac (e1.symm.trans hD)
  exact System.Placement.ext hp.symm ht.symm

end Dovetail

theorem omegaOmega
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    {X : (simulator code hcode hseed).State}
    (R : (simulator code hcode hseed).OmegaSequence (L.limitState (simulator code hcode hseed)))
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.omega L TL rfl) J := by
  refine ⟨SourceHistory.omega (OmegaDovetail.run (simulator code hcode hseed) L R)
      (OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R))
      ((OmegaDovetail.run_limitState (simulator code hcode hseed) L R).trans hR),
    fun i => leftTime L R i,?_,?_⟩
  · intro i
    change ℕ at i
    obtain ⟨h1,h2,h3⟩ := leftTime_spec L R i
    exact dovetail_node L R TL _ i h1 h2 h3
  · intro a b h
    exact leftTime_strict L R h

theorem omegaOmega' {G X : (simulator code hcode hseed).State}
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (hfin : L.limitState (simulator code hcode hseed) = G)
    (R : (simulator code hcode hseed).OmegaSequence G)
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.omega L TL hfin) J := by
  subst hfin
  exact omegaOmega L TL R hR

/-- the source analysis §4.4, `orderedMergeHistory`: an actual seed history of the endpoint
of any relative production, retaining every old event, its placement and the
old order, with the lookup embedding of the old history. -/
theorem orderedMergeHistory {G X : (simulator code hcode hseed).State}
    (H : SourceHistory code hcode hseed G)
    (relative : (simulator code hcode hseed).Produces G X) :
    ∃ J : SourceHistory code hcode hseed X,
    ∃ h : H.Embedding J,
    ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
      (∀ o, J.rank (io o) = h.rankMap (H.rank o)) ∧
      (∀ o, J.placement (io o) = H.placement o) ∧
      (∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)) := by
  have hext : ∃ J : SourceHistory code hcode hseed X, OrderedExt H J := by
    rcases relative with hfin | ⟨R,hR⟩
    · obtain ⟨qs,relRun⟩ := System.PlacementRun.exists_of_finiteProduces
        (simulator code hcode hseed) hfin
      exact finiteRel relRun H
    · cases H with
      | finite ps run => exact finiteOmega run R hR
      | omega L TL hfin => exact omegaOmega' L TL hfin R hR
  obtain ⟨J,hJ⟩ := hext
  exact ⟨J,embedding_of_ext hJ⟩

end

end Tile.Construction.Return.OrderedMerge



end

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime Tile.Construction.Tower.DecoratedCommit

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

/-- **`senderCommit_outgoing`** (output (i), outgoing): every registered outgoing occurrence has a
chain root `ρ` (the root of a registered dispatch ancestor) with the chain invariant `O[ρ, bay]` at
it and the targeted, ancestor-backed Commit of the record `chosen + 1` of `ρ` at its owner block. -/
theorem senderCommit_outgoing (F : ChainFacts code hcode hseed)
    (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      F.O ρ bay x ∧
      ∃ (hp : 1 ≤ ρ.chosen.val + 1 ∧ ρ.chosen.val + 1 ≤ code.tiles.length)
        (dc : DecoratedCommit history child (ancestry.registration child).source.owner),
        AncBacked raw dc ∧
        dc.commit.targetTile = Tile.Construction.Select.CarriedWordSelection.recTile code
            (ρ.chosen.val + 1) hp := by
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, -, hO⟩ := outgoing_O F ancestry child x hreg
  have hinvφ := inv_all F ancestry φ
  rw [hφ] at hinvφ
  change DispatchInv raw φ φd.source.root at hinvφ
  rw [hroot] at hinvφ
  obtain ⟨-, -, a, ha, haeq, b, hb, w, hback⟩ := hinvφ
  subst haeq
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO, ?_⟩
  have howner : (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) x).owner =
      b := by
    rw [hb]
    exact F.owner ρ bay x hO
  rw [hreg, howner]
  have hback' : BackedBelow raw child w := hback.trans hanc
  exact ⟨ha, (decoratedCommit_of_backedBelow w hback').1, ancBacked_of_backedBelow w hback',
    (decoratedCommit_of_backedBelow w hback').2.1⟩

end

end Tile.Construction.Labels.SenderOutputs



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

variable (T : Tower raw n)

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

end Prefix

/-- **`SenderCommitB`** (review the source analysis §3;
`Tile.Construction.Tower.BirthStep.SenderCommitB`): every outgoing occurrence registered in a
corrected tower has, in its own finite past, a decorated Commit of its owner block.  Setting A
(`senderCommit_outgoing` with the unconditional chain facts) on the prefix history of the tower
height, returned by `commitBack`. -/
theorem senderCommitB : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed := by
  intro source history raw n T p hp o hs
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source = .outgoing o := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨-, -, -, -, -, -, -, -, -, dc, -, -⟩ :=
    Tile.Construction.Labels.SenderOutputs.senderCommit_outgoing
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) _ o hreg
  rw [hreg] at dc
  have dc' := commitBack raw n dc
  rw [(K raw n).src_occ hp] at dc'
  exact ⟨dc'⟩

end

end Tile.Construction.Tower.Ancestry



end

-- source: Tile.Construction.Passes.Cbp.MaterialStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem owner_of_stage {s : AuthSource code hcode hseed} {target : Stage code}
    (h : stage s = some target) : s.owner = stageOwner target := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [stage, reduceCtorEq] at h <;> cases h <;> rfl
  | selectStation role choice => cases h; rfl
  | selectReturn role choice => cases h; rfl
  | dispatch role =>
    show role.owner = _
    rw [Tile.Construction.Dispatch.Anchor.owner_eq]
    simp only [stage] at h
    revert h
    generalize role.source = src
    cases src <;> intro h <;> cases h <;> rfl
  | outgoing role => cases h; rfl

theorem selector_owner {final : SelectReturnRole} {s : AuthSource code hcode hseed}
    (h : SelectorWriter final s) : s.owner = final.word.sender := by
  cases s with
  | selectStation role choice =>
      exact congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender h.1
  | selectReturn role choice =>
      exact congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender h.1
  | _ => exact (h : False).elim

/-- Every writer and every auxiliary of a recipe is stage-local or outgoing. -/
theorem recipe_sources {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∀ s, r.writer = some s → LocalOrOutgoing (stageOwner target) s) ∧
    (∀ s ∈ r.auxiliary, LocalOrOutgoing (stageOwner target) s) := by
  cases r with
  | receiver context phase need writer allowed site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inl rfl
    · simp [Recipe.auxiliary] at hs
  | selectReceiver context data need writer allowed word side parity frame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show context.receiver = data.word.sender
      rw [word]
      rfl
    · simp [Recipe.auxiliary] at hs
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
    · simp [Recipe.auxiliary] at hs
  | dispatchPrevious root phase need writer previous site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show writer.owner = root.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, precedes_root previous]
    · simp [Recipe.auxiliary] at hs
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity
      frame body last site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      exact Or.inl ((selector_owner allowed).trans owner)
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inl owner
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame
      allowed site =>
    have hc : context.word.sender = root.word.sender := by rw [word]; rfl
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show writer.owner = context.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, fanWriter_root allowed, hc]
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      left
      show gate.owner = context.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, source, hc]
      rfl
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩

theorem stage_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    stage (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) =
        some (dStage r.source) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;> rfl

theorem isEntry_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hd : dFirst r.source)
    (h0 : r.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;>
    first
    | exact ⟨hd, h0⟩
    | exact (hd : False).elim

theorem dispatch_join_stage {a b : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece}
    (j : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PieceJoin a b) :
    dStage (code := code) b = dStage a ∨ dFirst b := by
  cases j with
  | cbpNext => exact Or.inl rfl
  | cbpReset => exact Or.inl rfl
  | cbpBody => exact Or.inl rfl
  | cbpPhase root phase next exit key step output c first trace => exact Or.inr first
  | cbpFup root phase last exit key output c first => exact Or.inr first
  | fupNext => exact Or.inl rfl
  | fupReset => exact Or.inl rfl
  | fupFirstSegment => exact Or.inl rfl
  | fupSegment => exact Or.inl rfl
  | fupHead => exact Or.inl rfl
  | fupPass root pass next step c first => exact Or.inr first
  | fupFan root pass last c first => exact Or.inr first
  | fanNext => exact Or.inl rfl
  | fanReset => exact Or.inl rfl
  | fanHead => exact Or.inl rfl

theorem dispatch_pending_stage
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement parent child) :
    dStage (code := code) child.source = dStage parent.source := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at h
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -⟩ := h
    rw [hp, hc]
    subst hr
    have : phase' = phase := Fin.ext hph.symm
    subst this
    rfl
  · exact h.elim

theorem fanBranch_stage
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch parent child) :
    dStage (code := code) child.source = dStage parent.source := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at h
  split at h
  next root live root' live' bay hp hc =>
    rw [hp, hc]
    obtain ⟨hr, -⟩ := h
    subst hr
    rfl
  · exact h.elim

theorem isEntry_outStation (r : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    {w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
        {c : Fin w.bits.length}
    {t : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side odd w.bits c}
    (hs : r.source = .outStation w side odd c t) (hc : c.val = 0) (h0 : r.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r) := by
  rcases r with ⟨ref, parent, source, frame, fe, ne, index, choice, ce⟩
  subst hs
  exact ⟨hc, h0⟩

theorem outgoingJoin_entry
    {parent : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin parent child) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing child) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at h
  split at h
  next root live bay word side odd column trace hp hc =>
    obtain ⟨-, -, -, hcol, hidx, -⟩ := h
    exact isEntry_outStation child hc hcol hidx
  · exact h.elim

theorem outgoing_join_context {a b : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece}
    (j : Tile.Construction.Passes.Out.OutgoingSource.PieceJoin a b) : b.context = a.context := by
  cases j <;> rfl

theorem outgoing_pending_context
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement parent child) :
    child.source.context = parent.source.context := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement at h
  split at h
  next w d p c before w' d' p' c' after hp hc =>
    obtain ⟨hw, hd, hpp, -⟩ := h
    rw [hp, hc]
    subst hw hd hpp
    rfl
  · exact h.elim

theorem select_stage_congr {w w' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {s s' : Fin 4}
    {o o' : Bool} {f f' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    {e : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s}
        {e' : f'.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s'}
    (hw : w = w') (hs : s = s') (ho : o = o') (hf : f = f') :
    (Stage.select (code := code) ⟨w, s, o, f, e⟩) = .select ⟨w', s', o', f', e'⟩ := by
  subst hw hs ho hf
  rfl

/-- **Stage step.** Along every source edge, a child that is not a stage entry has the stage of
its parent (outgoing handoffs by `HandoffEntry`). -/
theorem stage_step (hhand : HandoffEntry code hcode hseed) {ref : EntryRef}
    {s₀ s : AuthSource code hcode hseed} (h : AuthSourceEdge ref s₀ s) {target : Stage code}
    (hst : stage s = some target) (hne : ¬ IsEntry s) : stage s₀ = some target := by
  cases h with
  | receiver context before after edge =>
    cases edge with
    | q6 => exact hst
    | q6Column => exact hst
    | q6Chain c i j column last first => exact (hne first).elim
    | chain => exact hst
    | chainProbe i row j last zero first => exact (hne first).elim
    | probe => exact hst
    | probeReset row reset i j same last first => exact (hne first).elim
    | reset => exact hst
    | resetProbe reset row i j next last first => exact (hne first).elim
    | probeApex => cases hst
    | apex => cases hst
    | claim => cases hst
    | claimRet i first => exact (hne first).elim
    | ret => exact hst
    | retCd i j last first => exact (hne first).elim
    | cd => exact hst
  | receiverSelect context index after last word side parity frame column first =>
    exact (hne ⟨column, first⟩).elim
  | selectStation before after oldChoice newChoice edge choice =>
    refine Eq.trans ?_ hst
    rcases edge with ⟨word, side, odd, frame, -⟩ | ⟨⟨word, side, odd, frame, -⟩, -⟩ |
      ⟨word, side, odd, frame, -⟩
    all_goals exact congrArg some (select_stage_congr word side odd frame)
  | selectReset before after choice edge =>
    refine Eq.trans ?_ hst
    obtain ⟨word, side, odd, frame, -⟩ := edge
    exact congrArg some (select_stage_congr word side odd frame)
  | selectReturn before after choice edge =>
    refine Eq.trans ?_ hst
    obtain ⟨word, side, odd, frame, -⟩ := edge
    exact congrArg some (select_stage_congr word side odd frame)
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact (hne (isEntry_dispatch after (by rw [piece]; exact columnZero) first)).elim
  | dispatch before after edge =>
    rw [stage_dispatch] at hst ⊢
    refine Eq.trans ?_ hst
    rcases edge.graph with ⟨source, -, -⟩ | ⟨-, refine, -⟩ | ⟨join, -, first, -⟩ | ⟨branch⟩
    · rw [source]
    · rw [dispatch_pending_stage refine]
    · rcases dispatch_join_stage (code := code) join with hj | hj
      · rw [hj]
      · exact (hne (isEntry_dispatch after hj first)).elim
    · rw [fanBranch_stage branch]
  | dispatchOutgoing before after edge => exact (hne (outgoingJoin_entry edge.graph)).elim
  | outgoing before after edge =>
    refine Eq.trans ?_ hst
    show some (Stage.outgoing before.source.context before.frame) =
      some (Stage.outgoing after.source.context after.frame)
    rcases hg : edge.graph with ⟨source, frame, -, -⟩ | ⟨frame, -, refine, -⟩ |
      ⟨join, frame, -, -, -⟩ | ⟨target, last, first, -⟩
    · rw [source, frame]
    · rw [outgoing_pending_context refine, frame]
    · rw [outgoing_join_context join, frame]
    · exact (hne (hhand before after edge target last first)).elim
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exact (hne ⟨firstColumn, first⟩).elim

/-- An `Initial` source is a stage entry. -/
theorem initial_isEntry {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) : IsEntry s := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      exact ⟨hc, hi⟩
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem atLE_self {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) : atLE prev reg c le_rfl = reg := by
  unfold atLE
  rw [dif_neg (Nat.lt_irrefl _)]

/-- The decoration of an earlier registered stage-local or outgoing source at the entry `c`. -/
theorem earlierPrior_of_seen {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n) (owner : Position 2)
    (s : AuthSource code hcode hseed)
    (hseen : SeenBefore (prevOf T c hc) s) (howner : LocalOrOutgoing owner s) :
    Nonempty (EarlierPrior (prevOf T c hc) c le_rfl owner s) := by
  obtain ⟨a, ha, hsource⟩ := hseen
  rcases howner with hlocal | ⟨o, rfl⟩
  · exact ⟨⟨a, ha, hsource, ParentDecoration.same hlocal⟩⟩
  · obtain ⟨dc⟩ := Tile.Construction.Tower.Ancestry.senderCommitB (code := code) (hcode := hcode)
      (hseed := hseed) finish history raw n T a (hc ▸ ha) o hsource
    exact ⟨⟨a, ha, hsource,
      ParentDecoration.represented (Tile.Construction.Tower.AdvanceCommit.advanceCommit ha dc)⟩⟩

/-- **Entry material.** At a stage entry, a source cover of every need gives the material. -/
theorem material_at_entry {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) {target : Stage code}
    (hstage : stage reg.source = some target) (hentry : IsEntry reg.source)
    (cover : ∀ i : Fin (needs hcode hseed target).length,
      Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get i))) :
    Nonempty (MaterialPrior (prevOf T c hc) reg target) := by
  let cv (i : Fin (needs hcode hseed target).length) := Classical.choice (cover i)
  have own := owner_of_stage hstage
  exact ⟨{
    entry := c
    at_or_before := le_rfl
    sameStage := by rw [atLE_self]; exact hstage
    first := by rw [atLE_self]; exact hentry
    recipe := fun i => (cv i).recipe
    realized := fun i => {
      writer := fun s hs => Classical.choice (earlierPrior_of_seen T c hc
        reg.source.owner s ((cv i).writer s hs) (by
          rw [own]
          exact (recipe_sources (cv i).recipe).1 s hs))
      auxiliary := fun s hs => Classical.choice (earlierPrior_of_seen T c hc
        reg.source.owner s ((cv i).auxiliary s hs) (by
          rw [own]
          exact (recipe_sources (cv i).recipe).2 s hs)) } }⟩

/-- **Non-entry stage witness.** A non-entry candidate with `EdgeData` has an earlier
registration (its raw parent) of the same stage and owner. -/
theorem nonentry_stage (hhand : HandoffEntry code hcode hseed) {raw : RawSkeleton history}
    {n : Nat} (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    {target : Stage code} (hstage : stage reg.source = some target) (hne : ¬ IsEntry reg.source) :
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c),
      stage (prevOf T c hc p hp).source = some target ∧
      (prevOf T c hc p hp).source.owner = reg.source.owner := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed a => exact (hne (initial_isEntry (hseedC a href))).elim
  | birth m =>
    obtain ⟨par, hpp, -, he⟩ := hbirthC m href
    have hps := stage_step hhand he hstage hne
    exact ⟨par, hpp, hps, (owner_of_stage hps).trans (owner_of_stage hstage).symm⟩

/-- **`MaterialStep` from the two remaining static/fibre items.** -/
theorem materialStep_of (hcover : EntryRecipeCover code hcode hseed)
    (hhand : HandoffEntry code hcode hseed) : MaterialStep code hcode hseed := by
  intro source history raw n T c hc reg hedge hselected target hstage
  by_cases hentry : IsEntry reg.source
  · exact material_at_entry T c hc reg hstage hentry
      (hcover source history raw n T c hc reg hedge hselected hentry target hstage)
  · obtain ⟨p, hp, hpstage, howner⟩ := nonentry_stage hhand T c hc reg hedge hstage hentry
    have hpN : history.rank p < n := hc ▸ hp
    obtain ⟨m⟩ := (T.2 p hpN).2.2.2 target hpstage
    exact ⟨materialPrior_mono hp (fun _ _ => rfl) rfl howner m⟩

/-- **`FrozenFiniteBirth`** (RX's `relative_extension` contract) from the same three items. -/
theorem frozenFiniteBirth_of' (hreg : SourceRegistration code hcode hseed)
    (hcover : EntryRecipeCover code hcode hseed) (hhand : HandoffEntry code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth code hcode hseed clean :=
  Tile.Construction.Tower.FrozenBirth.frozenFiniteBirth_of hreg
      Tile.Construction.Tower.Ancestry.senderCommitB
    (materialStep_of hcover hhand) clean

end

end Tile.Construction.Passes.Cbp.MaterialStep



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Intake.HandoffEntryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.HandoffEntryGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem entry_of_lift_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (hcontext : after.source.context = ⟨word,.lift1 parity⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem entry_of_copy_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
    (hcontext : after.source.context = ⟨word,.copy parity pass mode⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem bterm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {side : Fin 4} {odd : Bool} {exit : OutExit word side odd}
    (hsource : before.source = .bterm word side odd exit)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_lift_context after _ _ htarget.1.symm hfirst

theorem lift_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
    {key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey}
    {live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key}
    (hsource : before.source = .lift1 word parity key live)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem copy_zero_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val = 0)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hpass,if_true,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem column_zero_of_producer {L c : Nat} (hc : c < L)
    (h : Position.translate (columnOrigin L c) (pos (-1) 1 0) = pos (-1) 1 0) : c = 0 := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc] at h
  have hx := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at hx
  omega

theorem terminal_producer_ne {L : Nat} {x y z : Int} (hL : 0 < L)
    (h : Position.translate (columnOrigin L (L-1)) (pos x y z) = pos (-1) 1 0)
    (hx : 0 ≤ x) : False := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)] at h
  have he := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at he
  omega

/-- At the first move, the literal source producer determines an actual run entry. -/
theorem entry_of_producer (after : Occurrence) (hfirst : after.index.val = 0)
    (hproducer : after.source.producer = pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp only [SourcePiece.producer] at hproducer <;>
    simp only [SourcePiece.context] at hne <;> simp only [IsEntry]
  all_goals try simp only [cbpStationOrigin_eq] at hproducer
  all_goals first
    | exact hfirst
    | (refine ⟨?_,hfirst⟩; apply column_zero_of_producer _ hproducer; omega)
    | exact (terminal_producer_ne (List.length_pos_iff.mpr hne) hproducer (by omega)).elim

theorem frame_place_inj (frame : NativeFrame) {u v : Position 3}
    (h : frame.place u = frame.place v) : u = v := by
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow frame.turn.val)
  exact add_left_cancel h

/-- A handoff gate at the shifted entry producer enters the next run. -/
theorem entry_of_handoff_gate (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (shift : Position 3) (hframe : after.frame = before.frame.shift shift)
    (hgate : before.localMove.1 = shift + pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_producer after hfirst
  have hpos := hsuccessor.position
  change before.frame.place before.localMove.1 = after.frame.place after.predecessorLocal at hpos
  simp only [Occurrence.predecessorLocal,dif_pos hfirst] at hpos
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place,hgate] at hpos
  exact (add_left_cancel (frame_place_inj _ hpos)).symm

/-- All outgoing TDN route handoffs enter column zero of the next run. -/
theorem tdn_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 12} {parity : Bool}
    (hsource : before.source = .tdnRoute word pass parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget
    · simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
      exact htarget.2.symm
    · simp at htarget
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := Tile.Construction.Tower.PredSeams.tdnRoute_last word pass parity
      before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

/-- The last TDM route move is the same gate used by the TDN route body. -/
theorem tdmRoute_last (word : WordVersion) (pass : Fin 3) (mode parity : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdmRoute word pass mode parity).moves j).getLast? =
      some (pos (-1) 18 (-7),t) := by
  obtain ⟨en,hen,hc,-⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (tdmRouteSpell pass mode parity)) en.t),?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Tdn.RouteJ.routeBody,List.getLast?_map]
  rw [Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
    (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ (by rw [List.getLast?_map,hen]; rfl))]
  simp only [Option.map_some,Tile.Construction.Passes.Tdn.RouteJ.mvS,hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero,add_zero]
  rfl

/-- Both continuing and final TDM route handoffs enter the next run. -/
theorem tdm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 3} {mode parity : Bool}
    (hsource : before.source = .tdmRoute word pass mode parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := tdmRoute_last word pass mode parity before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem last_of_position {β : Type} {xs : List (Position 3 × β)} {p : Position 3}
    (h : (xs.map Prod.fst).getLast? = some p) : ∃ t, xs.getLast? = some (p,t) := by
  rw [List.getLast?_map] at h
  cases hx : xs.getLast? with
  | none => simp only [hx,Option.map_none,reduceCtorEq] at h
  | some m =>
      simp only [hx,Option.map_some,Option.some.injEq] at h
      exact ⟨m.2,congrArg some (Prod.ext h rfl)⟩

/-- The TRAVEL keyed return ends at its gate for every word length. -/
theorem travelRoute_last (word : WordVersion) (parity :
    Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (j : Fin 4) :
    ∃ t, ((SourcePiece.travelRoute word parity mode key live).moves j).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
      0))).map
      Prod.fst).getLast? = some (pos (-1) 18 0) := by decide +kernel
  have hbody : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,List.map_append,List.getLast?_append,
        hhead,Option.some_or]
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove,List.map_cons]
  exact Tile.Construction.Tower.PredSeams.getLast?_append_of [_] _ hbody

/-- Every TRAVEL keyed-route handoff enters the target run. -/
theorem travel_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
        {mode : Tile.Construction.Travel.TrvKey.Mode}
    {key : Tile.Construction.Travel.TrvKey.Key}
    {live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)}
    (hsource : before.source = .travelRoute word parity mode key live)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 0) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,travelReceiver] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0) hframe
  obtain ⟨t,ht⟩ := travelRoute_last word parity mode key live before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem getLast?_cons_of {α : Type} (a : α) (xs : List α) {m : α}
    (h : xs.getLast? = some m) : (a :: xs).getLast? = some m :=
  Tile.Construction.Tower.PredSeams.getLast?_append_of [a] xs h

theorem shearGo_last_position (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    ∀ (a b m : Tile.Construction.Passes.Lift.Lft1Shear.Move), b.1 =
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted a).1 →
      (a :: xs).getLast? = some m →
      ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearGo a b xs).getLast? =
        some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  induction xs with
  | nil =>
      intro a b m hb hm
      simp only [List.getLast?_singleton,Option.some.injEq] at hm
      subst m
      exact ⟨b.2,congrArg some (Prod.ext hb rfl)⟩
  | cons c xs ih =>
      intro a b m hb hm
      have hm' : (c :: xs).getLast? = some m := by
        simpa only [List.getLast?_cons_cons] using hm
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
      split
      · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
          (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a true) true) m rfl hm'
        exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ ht)⟩
      · split
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
            (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
                (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a false) false) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
              ht)⟩
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.shifted c) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ ht⟩

theorem shearMoves_last_position {xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move}
    {m : Tile.Construction.Passes.Lift.Lft1Shear.Move} (h : xs.getLast? = some m) :
    ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs).getLast? =
      some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  cases xs with
  | nil => simp at h
  | cons a xs => exact shearGo_last_position xs a (Tile.Construction.Passes.Lift.Lft1Shear.shifted
                  a) m rfl h

theorem setLastLaunch_positions (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (launch : String) :
    (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch).map Prod.fst =
        xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs => exact congrArg (List.cons a.1) ih

/-- COPY's source-order shear preserves its final gate and adds the upper-level offset. -/
theorem copy_last (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.copy word parity pass mode).moves j).getLast? =
      some (pos (-1) 18 7,t) := by
  have hhead : ((Tile.Construction.Passes.Lift.Lft1Route.headPiece parity .D).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    cases parity <;> decide +kernel
  have hroute : ((Tile.Construction.Passes.Lift.Lft1Route.routePieceN parity .D
      word.bits.length).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,List.map_append,
        List.getLast?_append,hhead,Option.some_or]
  have hordered : ((Tile.Construction.Passes.Lift.CopyFamily.orderedPass parity pass mode
      word.bits).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass,List.map_append,
        setLastLaunch_positions,List.getLast?_append,
      List.map_map,Function.comp_def]
    rw [hroute]
    rfl
  obtain ⟨t,ht⟩ := last_of_position hordered
  obtain ⟨u,hu⟩ := shearMoves_last_position ht
  refine ⟨plainTile j u,?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Lift.CopyFamily.shearedPass,
      List.getLast?_map,hu,Option.map_some]
  congr 1

/-- The second COPY pass enters TRAVEL in the shifted upper frame. -/
theorem copy_one_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val ≠ 0)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 7) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,if_neg hpass,Option.some.injEq,HandoffTarget.outgoing.injEq]
        at htarget
    exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 7) hframe
  obtain ⟨t,ht⟩ := copy_last word parity pass mode before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 7,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem drop_last_of_ne_nil {α : Type} (xs : List α) (k : Nat) (hne : xs.drop k ≠ []) :
    (xs.drop k).getLast? = xs.getLast? := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => simp at hne
      | cons a xs =>
          change xs.drop k ≠ [] at hne
          change (xs.drop k).getLast? = (a :: xs).getLast?
          have he := ih xs hne
          cases xs with
          | nil => simp at hne
          | cons b xs => simpa only [List.getLast?_cons_cons] using he

theorem shift_shift (frame : NativeFrame) (a b : Position 3) :
    (frame.shift a).shift b = frame.shift (a+b) :=
  congrArg (fun origin => (⟨origin,frame.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place frame a b)

/-- Consecutive DELAY generations use the literal upward frame shift. -/
theorem delay_next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (pos 0 17 0) := by
  change run.entryFrame.shift (pos 0 (17 * ((run.generation+1 : Nat) : Int)) 0) =
    (run.entryFrame.shift (pos 0 (17 * (run.generation : Int)) 0)).shift (pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext i
  fin_cases i <;> simp [pos] <;> ring

theorem delay_continuing_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Delay.Control.DKey) (L : Nat) :
    ∃ t, (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece mode parity key
        0 0 L).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece mode parity
      key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch mode parity key) (-1)
          0).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,List.map_map,
        Function.comp_def]
    decide +kernel
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,
      List.map_append,List.getLast?_append,
    hhead,Option.some_or,zero_sub]

theorem entry_of_delay_gate (before after : Occurrence) (run : DelayRun)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (hbefore : before.frame = run.frame) (hafter : after.frame = run.next.frame)
    (hgate : before.localMove.1 = pos (-1) 18 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0)
  · rw [hbefore,hafter,delay_next_frame]
  · rw [hgate]
    funext i
    fin_cases i <;> norm_num [pos]

/-- An idle DELAY reset enters the next generation at column zero. -/
theorem delay_idle_handoff_entry (before after : Occurrence) {run : DelayRun} {phase : Nat}
    {key : run.key = .idle phase}
    (hsource : before.source = .delayIdle run phase key)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity (.idle phase) run.word.bits.length
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map,ht,Option.map_some]
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

/-- A continuing DELAY deposit tail also enters the next generation at column zero. -/
theorem delay_tail_handoff_entry (before after : Occurrence) {run : DelayRun}
    {deposit : ∃ phase bit first final, run.key = .deposit phase bit first final}
    {continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true}
    (hsource : before.source = .delayTail run deposit continuing)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  let xs := Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
      run.parity run.key
    0 0 run.word.bits.length
  let cut := (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
      (32*(run.word.bits.length : Int)-1) 0 run.key).length
  have hne : xs.drop cut ≠ [] := by
    intro hnil
    have hlen := before.index.isLt
    have hz : before.source.moves before.frame.turn = [] := by
      rw [hsource]
      change (xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2)) = []
      rw [hnil]
      rfl
    have hzlen := congrArg List.length hz
    simp only [List.length_nil] at hzlen
    omega
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity run.key run.word.bits.length
  have hdrop : (xs.drop cut).getLast? = some (pos (-1) 18 0,t) :=
    (drop_last_of_ne_nil xs cut hne).trans ht
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    change ((xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2))).getLast? = _
    rw [List.getLast?_map,hdrop]
    rfl
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

end

end Tile.Construction.Intake.HandoffEntryGeometry



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- The exact first source station tile, using the already checked
shape's first-entry identity and the full original spelling. -/
theorem tdn_station_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.srcStation j p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j p b)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,relabelMove,hp,ht]
  rfl

/-- The next station's actual complete first tile has the same original
LO input for either next read bit. -/
theorem tdn_station_head_input (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j p b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))
      Tile.Checker.TreeStock.zm=some (Tile.Construction.Passes.Tdn.Core.lo j p 3) := rfl

end

end Tile.Construction.Passes.Tdm.TdnParents



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- A positive native bond keeps its complete tiles under the installed
outer renderer and the native frame. -/
theorem native_bond_link (f : NativeFrame) {a b : Tile.Construction.Passes.Lift.PaintChain.SMove}
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a b) :
    SLink (f.place a.1,plainTile f.turn a.2) (f.place b.1,plainTile f.turn b.2) := by
  obtain ⟨e,hpos,hbond⟩ := h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b.2 e.opposite) at hbond
  obtain ⟨l,ha,hb,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hbond
  rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  refine Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1 a.2 b.2 e.opposite ?_ l hb ?_
  · rw [←hpos]
    exact nbr_nbr_opposite _ _
  · rw [Direction.opposite_opposite]
    exact ha

/-- An original whole-pass native chain becomes a serial list of the exact
placed, fully rendered source moves. -/
theorem native_chain_serial (f : NativeFrame) (l :
    List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (h : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial (placed f (l.map fun m => (m.1,plainTile f.turn m.2))) := by
  intro i hi
  simp only [placed,List.length_map] at hi
  simp only [placed,List.getElem_map]
  exact native_bond_link f (Tile.Construction.Passes.Lift.PaintChain.bondChain_index l h i hi)

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

/-- The actual reset-tail head bonds to the first emitted return-body cell. -/
theorem tail0_bonds (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (m : Nat) :
    Bonds
        (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
        m),
        relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m+1)),
        relabel (Tile.Construction.Travel.J.portSpell p k)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0)))) := by
  have hdir : Tile.Construction.Family.SelectKeyedRoute.zp.opposite=zm := by decide
  have hdirT : zp.opposite=zm := by decide
  have hrecv : (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))) zm=some
      (Port.tailEdge 0) := by
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
        Tile.Construction.Passes.Out.BtermLiftJ.inDir,
        Tile.Construction.Passes.Out.BtermLiftJ.tileOf,tailStep,hdir] using
      (Tile.Construction.Passes.Out.BtermLiftJ.recv_face (Port.tailEdge 0))
  have hp : nbr (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell m)) zp=
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m+1)) := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
    simp [Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
        Tile.Construction.Passes.Out.BtermLiftJ.headCell,Tile.Construction.Passes.Out.BtermLiftJ.sh,
        zp]
  refine ⟨zp,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
    ((relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL) zp)
    ((relabel (Tile.Construction.Travel.J.portSpell p k)
        (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0)))) zp.opposite)
  apply (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mpr
  refine ⟨Tile.Construction.Travel.J.spellRL p k (.tailE 0),?_,?_,?_⟩
  · have hraw : Tile.Construction.Travel.J.tail0RL zp=some (.tailE 0) := by decide
    simp only [relabel,hraw,Option.map_some]
  · simp [relabel,Tile.Construction.Travel.J.portSpell,Tile.Construction.Travel.J.portRL,hrecv,
      hdirT]
  · exact Tile.Construction.Platform.Platform.glue_positive _

/-- The actual TRAVEL route starts at its real reset-tail head and omits the
reference route's trailing next-pass LU. All original body moves are retained. -/
theorem route_chain (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (m : Nat) :
    BondChain (Tile.Construction.Travel.J.trvRoute p k m) := by
  let g : Port → String := Tile.Construction.Travel.J.portSpell p k
  have href := goodRoute_bondChain Tile.Construction.Passes.Out.BtermLiftJ.refSys
      (MoveMap.relabel g)
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell m))
        (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)
    (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
  have hm : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map
      (MoveMap.relabel (G := Tile.Construction.Passes.Out.BtermLiftJ.refSys.glue) g).apply=
      (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map (fun mv => (mv.1,relabel g mv.2)) :=
          rfl
  rw [hm,Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append] at href
  have hbody := BondChain.of_append_left _ _ href
  obtain ⟨suffix,hcons⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons m
  have hbodyCons : BondChain
      ((Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,
          1)+Tile.Construction.Passes.Out.BtermLiftJ.sh (m+1)),
          relabel g (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))::
        suffix.map (fun mv => (mv.1,relabel g mv.2))) := by
    simpa only [hcons,List.map_cons,Tile.Construction.Passes.Out.BtermLiftJ.toMove] using hbody
  have hjoined : BondChain
      ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m),relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
            (fun mv => (mv.1,relabel g mv.2))) := by
    rw [hcons,List.map_cons]
    exact ⟨tail0_bonds p k m,hbodyCons⟩
  have hsource : (Tile.Construction.Travel.J.outRouteRL m).map
      (relabelMove (Tile.Construction.Travel.J.spellRL p k))=
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m),relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)::
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
          (fun mv => (mv.1,relabel (Tile.Construction.Travel.J.portSpell p k) mv.2)) := by
    clear hjoined hbodyCons hcons suffix hbody href hm g
    simp only [Tile.Construction.Travel.J.outRouteRL,List.map_cons,List.map_map,relabelMove,
        relabel_relabel,
      Tile.Construction.Travel.J.portSpell,Function.comp_def]
  change BondChain ((Tile.Construction.Travel.J.outRouteRL m).map
      (relabelMove (Tile.Construction.Travel.J.spellRL p k)))
  rw [hsource]
  exact hjoined

/-- The original station begins with its literal reader LU. -/
theorem station_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).head?=
      some (pos (-1) 1 1,Tile.Construction.Travel.TrvReader.readerTile p s b .lu) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,
    Tile.Construction.Travel.TrvReader.readerPiece, List.map_cons, List.cons_append,
        List.head?_cons,
    Tile.Construction.Travel.TrvReader.readerPos]

end Travel

/-- The exact emitted TRAVEL route is serial on its genuine head-plus-body
list, without an added future LU or a joint-system receiver law. -/
theorem travelRoute_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live k))
    (f : NativeFrame) :
    Serial (placed f ((SourcePiece.travelRoute w p mode k hk).moves f.turn)) := by
  exact native_chain_serial f _ (Travel.route_chain p k (w.bits.length-1))

/-- The exact first full tile of a placed source station. -/
theorem travelStation_head (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p
          (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Travel.station_head p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt)]
  rfl

/-- The exact DELAY station begins with its reader LU. -/
theorem delay_station_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Delay.Reader.readerTile
          mode p s b .lu) := rfl

/-- The actual first full rendered tile of a placed DELAY source station. -/
theorem delayStation_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [delay_station_head run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

/-- The exact first full tile of the placed TDN station. -/
theorem tdnStation_head (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdnStation w j p c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1)),plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
              j p (w.bits[c.val]'c.isLt))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head j p (w.bits[c.val]'c.isLt)]
  rfl

/-- The actual TDM reader keeps its full original six-face tile. -/
theorem tdm_station_head (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq j mode p b,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      hp,ht]
  rfl

/-- Both next read bits retain the same original TDM LO input. -/
theorem tdm_station_head_input (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
      (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mode p 3) := rfl

/-- The exact first full tile of the placed TDM station. -/
theorem tdmStation_head (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1)),plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p (w.bits[c.val]'c.isLt))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [tdm_station_head j mode p (w.bits[c.val]'c.isLt)]
  rfl

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Travel.HandoffSeams
section

set_option autoImplicit false

namespace Tile.Construction.Travel.HandoffSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm zp)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion Engine SourcePiece RunContext StringMove plainTile delayTile columnOrigin)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

/-- Original source: a complete route's body, omitting the reference LU. -/
theorem reference_last_bond
    (p : TParity) (k : Key) (m : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a) :
    Tile.Construction.Passes.Lift.PaintChain.Bonds a
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1),
       relabel (Tile.Construction.Travel.J.portSpell p k)
           Tile.Construction.Passes.Out.BtermLiftJ.luTile) := by
  let g : Tile.Construction.Family.SelectKeyedRoute.Port → String :=
    Tile.Construction.Travel.J.portSpell p k
  let F := Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel
    (G := Tile.Construction.Passes.Out.BtermLiftJ.refSys.glue) g
  let body := (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map F.apply
  let ex : Tile.Construction.Passes.Lift.PaintChain.SMove :=
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1),
     relabel g Tile.Construction.Passes.Out.BtermLiftJ.luTile)
  have hF : F.apply = Tile.Construction.Passes.Lift.Lift1J.relabelMove g := rfl
  have hex : F.apply (Tile.Construction.Passes.Out.BtermLiftJ.toMove
      (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      Tile.Construction.Passes.Out.BtermLiftJ.luEntry) = ex := by
    apply Prod.ext
    · change Tile.Construction.Passes.Out.BtermLiftJ.P ((0,18,1) + (32*(0 : Int)-1,0,0)) =
        Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1)
      decide
    · rfl
  have hc : Tile.Construction.Passes.Lift.PaintChain.BondChain (body ++ [ex]) := by
    have h := Tile.Construction.Passes.Lift.PaintChain.goodRoute_bondChain
      Tile.Construction.Passes.Out.BtermLiftJ.refSys F
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m))
      (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)
      (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
    simpa only [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append,
        List.map_singleton,
      hex,body] using h
  have hn : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m ≠ [] := by
    have ht : 0 < Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.length := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]; simp
    intro hz
    have he := congrArg List.length hz
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM, List.length_append,
      List.length_map, List.length_nil] at he
    omega
  have hbne : body ≠ [] := by
    intro hz
    cases hs : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m with
    | nil => exact hn hs
    | cons x xs => simp [body,hs] at hz
  have hlast : body.getLast? = some a := by
    have he :
        Tile.Construction.Travel.J.trvRoute p k m =
          (Tile.Construction.Passes.Out.BtermLiftJ.P
              (Tile.Construction.Passes.Out.BtermLiftJ.headCell m),
           relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL) ::
               body := by
      simp only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
          List.map_cons,List.map_map,
        body,hF,relabelMove,Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,g,
            Tile.Construction.Travel.J.portSpell,
        Function.comp_def] <;> rfl
    rw [he] at ha
    cases hb : body with
    | nil => exact False.elim (hbne hb)
    | cons x xs =>
        simp only [hb, List.getLast?_cons_cons] at ha
        simpa only [hb] using ha
  exact Tile.Construction.Passes.Lift.PaintChain.BondChain.last_bonds ex body a hc hlast

/-- Unlike a free direction witness, the reference has a single nonblank
receiving face. Consequently the last emitted tile is at (-1,18,0),
with the source launch on its actual zp port. -/
theorem reference_forces_zp
    (p : TParity) (k : Key) (m : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a) :
    a.1 = pos (-1) 18 0 ∧
    a.2 zp = some (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  obtain ⟨e, hp, hb⟩ := reference_last_bond p k m a ha
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e)
    ((relabel (Tile.Construction.Travel.J.portSpell p k)
        Tile.Construction.Passes.Out.BtermLiftJ.luTile) e.opposite) at hb
  obtain ⟨l, hsrc, hrecv, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp hb
  have he : e.opposite = zm := by
    by_contra h
    have hn :
      (relabel (Tile.Construction.Travel.J.portSpell p k)
          Tile.Construction.Passes.Out.BtermLiftJ.luTile) e.opposite = none := by
      simp [relabel,Tile.Construction.Passes.Out.BtermLiftJ.luTile,
        show Tile.Construction.Family.SelectKeyedRoute.zm = zm by decide,h]
    rw [hn] at hrecv
    cases hrecv
  have he' : e = zp := by
    have ht := congrArg Direction.opposite he
    simpa only [Direction.opposite_opposite, show zm.opposite = zp by decide] using ht
  subst e
  have hlabel : l = Tile.Construction.Travel.TrvRoute.nextLaunch p k := by
    have hx := Tile.Construction.Travel.J.exit_launch p k
    exact Option.some.inj (hrecv.symm.trans (by
      simpa only [show Tile.Construction.Family.SelectKeyedRoute.zm = zm by decide,
        show zp.opposite = zm by decide] using hx))
  subst l
  change nbr a.1 zp = pos (-1) 18 1 at hp
  have hcell : nbr (pos (-1) 18 1) zm = a.1 := by
    rw [← hp]
    simpa only [show zp.opposite = zm by decide] using nbr_nbr_opposite a.1 zp
  constructor
  · have hn : nbr (pos (-1) 18 1) zm = pos (-1) 18 0 := by decide
    rw [hn] at hcell
    exact hcell.symm
  · exact hsrc

/-- In these quarter turns the launch axis is not rotated. -/
theorem turn_zm (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zm = zm := by
  fin_cases j <;> rfl

theorem turn_zp (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zp = zp := by
  fin_cases j <;> rfl

theorem actual_receiver (w : WordVersion) (p : TParity) (k : Key)
    (f : NativeFrame) :
    Tile.Construction.Passes.Out.OutgoingSource.travelReceiver w p k f =
      .outgoing (actualNextCtx w p k f) f := by
  cases k <;> rfl

/-- The suffix-indexed station origin is zero at actual column zero.
This does not replace the original station-origin recurrence. -/
theorem column_origin_first (L : Nat) :
    columnOrigin L 0 = (0 : Position 3) := by
  unfold columnOrigin Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  funext a
  simp [Position.translate_apply]

/-- Actual first TRAVEL block, including its full reader tile. -/
theorem first_trv (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p.flip mu⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial mu)
        (w.bits[0]'hL) .lu)) := by
  have h0 := Tile.Construction.Arm.Parents.travelStation_head w p.flip mu
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hfirst :
      (placed f ((SourcePiece.travelStation w p.flip mu ⟨0,hL⟩).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial mu) (w.bits[0]'hL) .lu)) := by
    have hc : Engine.stateAt (.travel mu) w.bits 0 = Tile.Construction.Travel.TrvControl.initial
        mu := rfl
    simpa only [column_origin_first,hc,Position.translate,zero_add] using h0
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces,
    List.flatMap_append,List.flatMap_map,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- Actual first DELAY block. Generation 0 has the same original word and
initial control; the renderer is DELAY's delayTile, not plainTile. -/
theorem first_delay (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
      ⟨w,f,Tile.Construction.Travel.TrvRoute.delayMode mu,p.flip,0⟩
    ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile
        (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
        Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
  dsimp only
  let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
    ⟨w,f,Tile.Construction.Travel.TrvRoute.delayMode mu,p.flip,0⟩
  have hbits : run.word.bits = w.bits := rfl
  have hini : run.initial = Tile.Construction.Passes.Delay.Control.initial := by
    cases mu <;> rfl
  have hrun : 0 < run.word.bits.length := by simpa only [hbits] using hL
  have h0 := Tile.Construction.Arm.Parents.delayStation_head run
    (⟨0,hrun⟩ : Fin run.word.bits.length) f
  have hfirst :
      (placed f ((SourcePiece.delayStation run ⟨0,hrun⟩).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
            Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
    have hc : Engine.stateAt (.delay run.initial) w.bits 0 =
        Tile.Construction.Passes.Delay.Control.initial := hini
    simpa only [column_origin_first,hc,hbits,Position.translate,zero_add] using h0
  change ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun Q =>
    placed f (Q.moves f.turn)).head? = _
  simp only [Tile.Construction.Arm.Passes.delayPieces,List.flatMap_append,List.flatMap_map,
    Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hrun _ hfirst)

/-- The accepted native TDM head keeps its full source spelling. -/
theorem first_tdm (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
      ⟨w,.tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell (0 : Fin 3)
          (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool (w.bits[0]'hL))
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have h0 := Tile.Construction.Arm.Parents.tdmStation_head w 0
    (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool ⟨0,hL⟩ f
  have hfirst := h0
  simp only [column_origin_first,Position.translate,zero_add] at hfirst
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- The accepted native TDN head is the genuine structural reader. -/
theorem first_tdn (w : WordVersion) (p : TParity) (pass : Fin 12)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn pass p.flip.toBool⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (relabel
        (Tile.Construction.Passes.Tdn.StructJ.spellN pass p.flip.toBool (w.bits[0]'hL))
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have h0 := Tile.Construction.Arm.Parents.tdnStation_head w pass p.flip.toBool ⟨0,hL⟩ f
  have hfirst := h0
  simp only [column_origin_first,Position.translate,zero_add] at hfirst
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- The literal next-pass flattened source's first full move, for each of
the ELEVEN keys. Case splitting is over the fixed source key grammar, not
over any table, state, stock, or future path. -/
theorem actual_next_head (w : WordVersion) (p : TParity)
    (key : Key) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces (actualNextCtx w p key f)).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      originalFirst p key (w.bits[0]'hL) f.turn) := by
  cases key with
  | contD => exact first_trv w p .D f hL
  | contT => exact first_trv w p .T f hL
  | nextD => exact first_trv w p .D f hL
  | nextT => exact first_trv w p .T f hL
  | delayD => exact first_delay w p .D f hL
  | delayT => exact first_delay w p .T f hL
  | tdmD => exact first_tdm w p .D f hL
  | tdmT => exact first_tdm w p .T f hL
  | tdn0 => exact first_tdn w p 0 f hL
  | tdn1 => exact first_tdn w p 3 f hL
  | tdn3 => exact first_tdn w p 9 f hL

/-- DELAY's non-gate north LO is tagged at source frame zero and receives
one ordinary Tile.Construction.Frames.Frozen suffix. The gate is a DIFFERENT constructor
(.gate) with a source @F1 tag and is not rewritten here. -/
theorem delay_first_frozen_face
    (j : Fin 4) (mu : Tile.Construction.Travel.TrvKey.Mode) (p : TParity) (b : Bool) :
    (delayTile j (Tile.Construction.Passes.Delay.Reader.readerTile
      (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
      Tile.Construction.Passes.Delay.Control.initial b .lu)) zm =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip mu)) := by
  change (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.Reader.readerTile (Tile.Construction.Travel.TrvRoute.delayMode
        mu)
      p.flip Tile.Construction.Passes.Delay.Control.initial b .lu)) zm = _
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm = zm := by
    fin_cases j <;> rfl
  rw [hz]
  simp only [Tile.Construction.Passes.Delay.Reader.readerTile, Option.map_some]
  change some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.north (Tile.Construction.Travel.TrvRoute.delayMode mu)
      (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3)) j) = _
  congr 1
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip mu,(0 : Fin 4)+j) =
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
        mu)
  rw [zero_add,Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

/-- The complete genuine head's receiving zm face, for all four families.
TDN is reduced to the original 0/3/9 keys and the existing structural
tdn_station_head_input / trv_tdn_launch_struct facts. -/
theorem actual_first_launch (p : TParity) (k : Key)
    (j : Fin 4) (b : Bool) :
    originalFirst p k b j zm =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Travel.TrvRoute.nextLaunch p
          k)) := by
  have frozen {t : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String} {l : String}
      (h : t zm = some l) :
      plainTile j t zm = some (Tile.Construction.Frames.Frozen.label j l) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, ← turn_zm j,
      Tile.Construction.Family.OwnedFrame.tile_face, h]
    rfl
  cases k with
  | contD => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .contD .D rfl b)
  | nextD => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .nextD .D rfl b)
  | contT => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .contT .T rfl b)
  | nextT => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .nextT .T rfl b)
  | delayD =>
      exact delay_first_frozen_face j .D p b
  | delayT =>
      exact delay_first_frozen_face j .T p b
  | tdmD =>
      exact frozen (by
        rw [Tile.Construction.Arm.Parents.tdm_station_head_input]
        rfl)
  | tdmT =>
      exact frozen (by
        rw [Tile.Construction.Arm.Parents.tdm_station_head_input]
        rfl)
  | tdn0 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (0 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm
  | tdn1 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (3 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm
  | tdn3 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (9 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm

/-- The returned frame is exactly shifted by seventeen units in y;
the source reference exit is the genuine first-reader position. -/
theorem next_position (f : NativeFrame) :
    (f.shift (pos 0 17 0)).place (pos (-1) 1 1) =
      f.place (pos (-1) 18 1) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext i
  fin_cases i <;>
    simp [pos, Position.translate_apply] <;> omega

/-- The last genuine TRAVEL route tile bonds to the precise full
key-selected first reader, including DELAY's distinct renderer. Here
sLink_of_port, not a whole-tile replacement lemma, is used. -/
theorem reference_to_actual_first
    (p : TParity) (key : Key) (m : Nat) (f : NativeFrame)
    (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (b : Bool)
    (ha : (Tile.Construction.Travel.J.trvRoute p key m).getLast? = some a) :
    SLink
      (f.place a.1, plainTile f.turn a.2)
      ((f.shift (pos 0 17 0)).place (pos (-1) 1 1),
       originalFirst p key b f.turn) := by
  obtain ⟨hcell, hport⟩ := reference_forces_zp p key m a ha
  have hp : Position.translate zm.step
        ((f.shift (pos 0 17 0)).place (pos (-1) 1 1)) =
        f.place a.1 := by
    rw [next_position]
    have hs := Tile.Construction.Intake.DeliveryLinks.place_step f (pos (-1) 18 1) zm
    rw [turn_zm] at hs
    rw [← hs]
    rw [hcell]
    have hn : Position.translate zm.step (pos (-1) 18 1) = pos (-1) 18 0 := by decide
    rw [hn]
  have hsource :
      (plainTile f.turn a.2) zp =
        some (Tile.Construction.Frames.Frozen.label f.turn
          (Tile.Construction.Travel.TrvRoute.nextLaunch p key)) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, ← turn_zp f.turn,
      Tile.Construction.Family.OwnedFrame.tile_face, hport]
    rfl
  have hrecv := actual_first_launch p key f.turn b
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm hp
    (Tile.Construction.Frames.Frozen.label f.turn (Tile.Construction.Travel.TrvRoute.nextLaunch p
        key))
    hrecv (by simpa only [show zm.opposite = zp by decide] using hsource)

/-- Endpoint relation on the EXACT next flattened pass.
Neither pass list is replaced by a reference or an alternative model. -/
theorem travel_next_seam_fixed
    (w : WordVersion) (p : TParity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) = some (.live key))
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    let route := SourcePiece.travelRoute w p mode key hk
    let w' := w.write route.output
    let f' := f.shift (pos 0 17 0)
    let ctx := actualNextCtx w' p key f'
    route.handoff f = some (.outgoing ctx f') ∧
      (∃ a, (placed f (route.moves f.turn)).getLast? = some a) ∧
      (∃ b, ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b) ∧
      ∀ a b,
        (placed f (route.moves f.turn)).getLast? = some a →
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b →
        SLink a b := by
  dsimp only
  let route := SourcePiece.travelRoute w p mode key hk
  let w' := w.write route.output
  let f' := f.shift (pos 0 17 0)
  let ctx := actualNextCtx w' p key f'
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.travel mode) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have hh := actual_next_head w' p key f' hL'
  have hroute_ne : Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1) ≠ [] := by
    simp [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL]
  obtain ⟨rawLast, hrawLast⟩ :
      ∃ a, (Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1)).getLast? = some a := by
    cases hlast : (Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1)).getLast? with
    | some a => exact ⟨a,rfl⟩
    | none =>
        exact False.elim (hroute_ne (List.getLast?_eq_none_iff.mp hlast))
  let a : Move :=
    (f.place rawLast.1, plainTile f.turn rawLast.2)
  let b : Move :=
    (f'.place (pos (-1) 1 1),
      originalFirst p key (w'.bits[0]'hL') f'.turn)
  have hlast :
      (placed f (route.moves f.turn)).getLast? = some a := by
    simp only [route, SourcePiece.moves, placed, List.map_map,
      List.getLast?_map]
    rw [hrawLast]
    rfl
  have hhead :
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)).head? = some b := by
    exact hh
  have hturn : f'.turn = f.turn := rfl
  have hlink : SLink a b := by
    dsimp only [a,b]
    rw [hturn]
    exact reference_to_actual_first p key (w.bits.length-1) f rawLast
      (w'.bits[0]'hL') hrawLast
  refine ⟨?_, ⟨a,hlast⟩, ⟨b,hhead⟩, ?_⟩
  · change some (Tile.Construction.Passes.Out.OutgoingSource.travelReceiver w' p key f') =
      some (.outgoing ctx f')
    rw [actual_receiver]
  · intro a' b' ha hb
    rw [hlast] at ha
    rw [hhead] at hb
    cases ha
    cases hb
    exact hlink

end

end Tile.Construction.Travel.HandoffSeams



end

-- source: Tile.Construction.Passes.Delay.HandoffEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

theorem delta_phase (s : DState) (b : Bool) :
    statePhase (delta s b).2 = statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v <;> rfl

theorem run_phase (s : DState) : ∀ w,
    statePhase (Tile.Construction.Passes.Delay.Word.run s w).2 = statePhase s
  | [] => rfl
  | b::w => (run_phase (delta s b).2 w).trans (delta_phase s b)

theorem start_phase (ph : Nat) (first : Bool) :
    statePhase (startOf ph first) = ph%32 := by
  unfold startOf
  dsimp only
  split <;> rfl

theorem passStart_phase (g : Nat) :
    statePhase (Tile.Construction.Passes.Delay.Word.passStart g) = g%32 := by
  by_cases hg : g=0
  · subst g
    exact start_phase 0 true
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,hg,if_false]
    rw [start_phase,Nat.mod_mod]

/-- Final deposits pass the original suppression guard, so their held bit
is true and their first-output flag is false. No header-word premise. -/
theorem key_final_fields (s : DState) (ph : Nat) (bit first : Bool)
    (hk : keyOf s=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=statePhase s ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase ph=true := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle q => cases hk
  | output q f held seen =>
    cases f <;> cases held <;> cases seen <;>
      simp_all [keyOf,statePhase,Tile.Construction.Passes.Delay.Word.isOutPhase,q.isLt]
    obtain ⟨rfl,_,_⟩ := hk
    refine ⟨q.isLt,?_⟩
    simpa only [valid,Bool.not_false,Bool.true_or,Bool.and_true] using hv

/-- Exact control data of every final original DELAY key, including
arbitrary malformed words and generations. -/
theorem final_key_data (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=run.generation%32 ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase (run.generation%32)=true := by
  have hk' := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hk'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
    (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2 = _ at hk'
  have hf := key_final_fields _ ph bit first hk'
  have hp := (run_phase (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).trans
      (passStart_phase run.generation)
  have hph := hf.2.2.1.trans hp
  exact ⟨hf.1,hf.2.1,hph,hph ▸ hf.2.2.2⟩

/-- The actual source target preserves the original word and turned frame.
Its context alone does not assert which child source constructor occurs. -/
theorem final_target (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    before.frame=run.frame ∧
    after.source.context=⟨run.word.write run.original.bits,
      .travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode)⟩ ∧
    after.frame=run.turnedFrame := by
  have hb := before.frame_eq
  rw [hsource] at hb
  change before.frame=run.frame at hb
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hk,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact ⟨hb,htarget.1.symm,htarget.2.symm⟩

/-- An actual outgoing target excludes every nonfinal source key. -/
theorem target_final_key (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    ∃ ph bit first,run.key=.deposit ph bit first true := by
  rw [hsource] at htarget
  cases hk : run.key with
  | idle ph => simp [SourcePiece.handoff,hk] at htarget
  | dormant => simp [SourcePiece.handoff,hk] at htarget
  | deposit ph bit first final =>
    cases final with
    | false => simp [SourcePiece.handoff,hk] at htarget
    | true => exact ⟨ph,bit,first,rfl⟩

/-- The actual last fresh tile, with the original repaired full renderer. -/
theorem final_localMove (before : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length) :
    before.localMove=
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile (depositParams run dep)
            before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex
              (depositParams run dep))) := by
  obtain ⟨hb,hf,_,_⟩ := final_key_data run ph bit first hk
  subst bit
  subst first
  let a := depositParams run dep
  have hka : Tile.Construction.Passes.Delay.DepositRepairStock.key a=.deposit ph true false true :=
      hk
  have hgeo := (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hka).1
  have hn : 0<(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start a
    rw [hr]
    simp
  have hl : (before.source.moves before.frame.turn).getLast?=
      some (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map]
    rw [Tile.Construction.Arm.Parents.finRange_last hn]
    simp only [Option.map_some]
    change some (_,_) = some (_,_)
    rw [show (⟨(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length-1,by omega⟩ :
      Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
          a).length)=Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a from rfl]
    rw [hgeo]
  exact Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast hl

theorem run_word_length (run : DelayRun) :
    run.word.bits.length=run.original.bits.length :=
  Tile.Construction.Passes.Delay.Word.stageRow_length _ _

theorem column_point (L c : Nat) (hc : c<L) (x y z : Int) :
    Position.translate (columnOrigin L c) (pos x y z)=
      pos (32*(c:Int)+x) y z := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  funext d
  fin_cases d <;> simp [Position.translate,pos] <;> ring

/-- Cancel the same original entry frame from the two exact source sites.
The recipient is the genuine quarter-turned frame, not a parallel copy. -/
theorem frame_contact_coordinate (run : DelayRun) (ph : Nat) (c : Int)
    (hp : run.frame.place
        (pos (32*(run.original.bits.length:Int)+13)
          (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
      run.turnedFrame.place (pos (32*c-1) 1 0)) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-c)-15 := by
  rcases run with ⟨original,⟨origin,turn⟩,mode,parity,generation⟩
  change 17*(generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
      ph=
    32*((original.bits.length:Int)-c)-15
  fin_cases turn <;>
    have hx := congrFun hp 0 <;>
    have hy := congrFun hp 1 <;>
    simp [DelayRun.frame,DelayRun.turnedFrame,NativeFrame.place,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate,pos,Matrix.vecHead,Matrix.vecTail,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hx hy <;> omega

theorem final_parent_point (run : DelayRun) (ph : Nat)
    (hL : 0<run.original.bits.length) :
    Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
      (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
    pos (32*(run.original.bits.length:Int)+13)
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0 := by
  rw [run_word_length,column_point _ _ (by omega)]
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast]
  congr 1
  ring

/-- The exact station coordinate equation follows from the original
SourceSuccessor predecessor position. No height equation is assumed. -/
theorem station_contact_coordinate (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-(c.val:Int))-15 := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hb]; exact c.isLt
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph (by omega),column_point _ _ c.isLt] at hp
  exact frame_contact_coordinate run ph c.val hp

/-- A route child's producer has effective column L. Its exact coordinate
would require a negative height below the minimum original deposit offset. -/
theorem route_contact_false (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (hchild : after.source=.travelRoute w p mode key live) : False := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hn := after.nonemptyWord
  rw [hctx] at hn
  change run.original.bits≠[] at hn
  have hL := List.length_pos_iff.mpr hn
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph hL,hb,column_point _ _ (by omega)] at hp
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast] at hp
  have hnum : 32*((run.original.bits.length:Int)-1)+31=
      32*(run.original.bits.length:Int)-1 := by ring
  rw [hnum] at hp
  have he := frame_contact_coordinate run ph run.original.bits.length hp
  have hm := Nat.mod_lt (17*ph) (by decide : 0<32)
  have hg : (0:Int)≤run.generation := Nat.cast_nonneg _
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at he
  omega

/-- Actual contact bounds the output count directly; no claim about
arbitrarily late stages or post-exhaustion rows is needed. -/
theorem contact_outsBefore (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) (c : Nat)
    (hc : c<run.original.bits.length)
    (he :
        17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        ph=
      32*((run.original.bits.length:Int)-(c:Int))-15) :
    Tile.Construction.Passes.Delay.Word.outsBefore run.generation=run.original.bits.length-c-1 := by
  obtain ⟨_,_,hph,hOut⟩ := final_key_data run ph bit first hk
  have hphase : outputPhase
      (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32)=true := by
    have hbound : run.generation%32<32 := Nat.mod_lt _ (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hbound] at hOut
    exact hOut
  have hb := Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
    (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32) hphase
  have hr : (17*(run.generation%32))%32=(17*run.generation)%32 := by
    simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at hb he
  rw [hph,hr] at he
  rw [hr] at hb
  have hrem : (17*run.generation)%32≤16 := by omega
  have hnat : 17*run.generation=
      32*(run.original.bits.length-c-1)+(17*run.generation)%32 := by omega
  unfold Tile.Construction.Passes.Delay.Word.outsBefore
  omega

/-- A true original header and the actual contact force column zero.
The positive-column branch supplies the length bound for stage_keys. -/
theorem station_true_header_column_zero (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c)
    (hhead : run.original.bits.head?=some true) : c.val=0 := by
  have he := station_contact_coordinate before after run dep ph bit first hk hsource
    hsuccessor htarget hlast hfirst w p mode c hchild
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hbits : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hbits]; exact c.isLt
  by_contra hc0
  have hL : 2≤run.original.bits.length := by omega
  have hm := contact_outsBefore run ph bit first hk c.val hc he
  have hout := (final_key_data run ph bit first hk).2.2.2
  have hg := (Tile.Construction.Passes.Delay.Word.output_iff run.generation).2 hout
  have hstage := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hhead hL).1
    (Tile.Construction.Passes.Delay.Word.outsBefore run.generation) (by rw [hm]; omega)
  rw [hg] at hstage
  have hkey := hk.symm.trans ((Tile.Construction.Passes.Delay.Generation.run_key_eq run).trans
      hstage)
  have hfinal := (DKey.deposit.inj hkey).2.2.2
  have hlastout : Tile.Construction.Passes.Delay.Word.outsBefore run.generation=
      run.original.bits.length-1 := of_decide_eq_true hfinal.symm
  omega

/-- Only the two literal header rows are inspected. -/
theorem travel_header_false_sink (mode : Tile.Construction.Travel.TrvKey.Mode) :
    Tile.Construction.Travel.TrvControl.step (Tile.Construction.Travel.TrvControl.initial mode)
        false=badState := by
  cases mode <;> decide

/-- Only the two transitions of literal row 11 are inspected. -/
theorem travel_sink_absorbing (b : Bool) :
    Tile.Construction.Travel.TrvControl.step badState b=badState := by
  cases b <;> decide

theorem sink_prefix_run (mode : Tile.Construction.Travel.TrvKey.Mode) : ∀ xs : List Bool,
    (bitRun (Engine.delta (.travel mode)) badState xs).2=badState
  | [] => rfl
  | b::bs => by
    have hs := travel_sink_absorbing b
    simpa only [bitRun,Engine.delta,hs] using sink_prefix_run mode bs

/-- Every positive original prefix beginning false has actual state 11;
this is induction on the remaining input, not a controller census. -/
theorem false_header_prefix_sink (mode : Tile.Construction.Travel.TrvKey.Mode)
    (w : List Bool) (c : Nat) (hw : w.head?=some false) (hc : 0<c) :
    Engine.stateAt (.travel mode) w c=badState := by
  obtain ⟨rest,hr⟩ : ∃ rest,w.take c=false::rest := by
    cases w with
    | nil => simp at hw
    | cons b bs =>
      have hb : b=false := by simpa using hw
      subst b
      cases c with
      | zero => omega
      | succ c => exact ⟨bs.take c,rfl⟩
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,hr,bitRun,
      Engine.delta,Engine.initial]
  rw [travel_header_false_sink]
  exact sink_prefix_run mode rest

/-- These four closed mode/parity spellings use only literal state 11. -/
theorem sink_lo_ne_gate (mode : Mode) (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p badState 3)≠
      Tile.Construction.Family.F0DelayTagged.gateBase mode p := by
  cases mode <;> cases p <;> decide

/-- The complete source LO spelling after a false header cannot be the
original DELAY launch gate at any positive actual prefix. -/
theorem false_header_lo_ne_gate (mode : Tile.Construction.Travel.TrvKey.Mode) (dmode : Mode)
    (p : Parity) (w : List Bool) (c : Nat)
    (hw : w.head?=some false) (hc : 0<c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mode) w c) 3)≠
        Tile.Construction.Family.F0DelayTagged.gateBase dmode p := by
  rw [false_header_prefix_sink mode w c hw hc]
  exact sink_lo_ne_gate dmode p

theorem entry_routeDirection_translate
    (v a b : Position 3) :
    Tile.Construction.Select.Select.routeDirection
        (Position.translate v a) (Position.translate v b) =
      Tile.Construction.Select.Select.routeDirection a b := by
  unfold Tile.Construction.Select.Select.routeDirection
  have hf :
      (fun d : Direction 3 =>
        decide (nbr (Position.translate v a) d =
          Position.translate v b)) =
      (fun d : Direction 3 => decide (nbr a d = b)) := by
    funext d
    rw [Tile.Checker.FiniteSingletonTrace.route_nbr_translate]
    simp only [(Position.translate_injective v).eq_iff]
  rw [hf]

/-- The actual LU lies at local (-1,1,1), its declared producer
    at (-1,1,0). This is a six-direction lookup, not a state census. -/
theorem entry_lu_raw_inFace (v : Position 3) :
    Tile.Construction.Select.Select.routeDirection
      (Position.translate v (pos (-1) 1 1))
      (Position.translate v (pos (-1) 1 0)) = zm := by
  rw [entry_routeDirection_translate]
  decide

/-- The original first physical move is obtained from the emitted list,
    without discarding any faces of its full tile. -/
theorem occurrence_placed_head_zero
    (r : Occurrence) (hzero : r.index.val = 0) :
    (Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (r.source.moves r.frame.turn)).head? =
      some (r.position,r.tile) := by
  have hn : 0 < (r.source.moves r.frame.turn).length := by
    have hi := r.index.isLt
    omega
  have hraw :
      (r.source.moves r.frame.turn).head? =
        some r.localMove := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
    simp only [Occurrence.localMove,hzero]
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  rw [List.head?_map,hraw]
  rfl

/-- The exact source-selected TRAVEL station, at its actual first
    occurrence, exposes the complete physical LU tile and the genuine
    downward input direction. -/
theorem actual_travel_first_lu
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) ∧
      after.inputFace = zm := by
  have hh := Tile.Construction.Arm.Parents.travelStation_head
    w p mu c after.frame
  have hocc := occurrence_placed_head_zero after hfirst
  rw [hchild] at hocc
  have hpair := Option.some.inj (hocc.symm.trans hh)
  have htile :
      after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) :=
    congrArg Prod.snd hpair
  have hlocal :
      after.localMove.1 =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1) := by
    have hp := congrArg Prod.fst hpair
    change after.frame.place after.localMove.1 =
      after.frame.place
        (Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1)) at hp
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow
        after.frame.turn.val)
    exact add_left_cancel hp
  have hpred :
      after.predecessorLocal =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 0) := by
    simp only [Occurrence.predecessorLocal,dif_pos hfirst]
    rw [hchild]
    rfl
  refine ⟨htile,?_⟩
  unfold Occurrence.inputFace
  rw [hlocal,hpred,entry_lu_raw_inFace]
  change QuarterTurn.rotateDirection
    (Tile.Construction.Native.QT.rhoPow after.frame.turn.val) zm = zm
  generalize after.frame.turn = t
  fin_cases t <;> rfl

theorem actual_travel_first_lu_face
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile zm =
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) := by
  have ht := (actual_travel_first_lu after w p mu c hchild hfirst).1
  rw [ht,Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Frames.Frozen.tile_apply]
  have hz :
      ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow after.frame.turn.val)).symm zm) = zm := by
    generalize after.frame.turn = t
    fin_cases t <;> rfl
  rw [hz]
  simp [Tile.Construction.Travel.TrvReader.readerTile]

/-- the source analysis: the original full parent F1-tagged gate and the original
    first TRAVEL station .lu receiver have the same BASE LO String.
    No extra assumptions, no source replacement, no global theorem. -/
theorem final_station_lo_contact
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key = .deposit ph bit first true)
    (hsource : before.source = .delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 =
      (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0)
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase run.mode p := by
  let a := depositParams run dep

  /- 1. Checked control and target APIs: no repeated phase derivation. -/
  have hfields := final_key_data run ph bit first hk
  have hkey : Tile.Construction.Passes.Delay.DepositRepairStock.key a =
      .deposit ph true false true := by
    change run.key = .deposit ph true false true
    simpa only [hfields.1,hfields.2.1] using hk
  obtain ⟨hbefore,hcontext,hafter⟩ :=
    final_target before after run dep ph bit first hk hsource htarget
  have hparity : p = uniformLaunch run.parity ph := by
    have hctx := congrArg RunContext.kind hcontext
    rw [hchild] at hctx
    change RunKind.travel p mu =
      RunKind.travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode) at hctx
    injection hctx with hpar _
  have hturn : after.frame.turn =
      (1 : Fin 4) + before.frame.turn := by
    calc
      after.frame.turn = run.turnedFrame.turn :=
        congrArg NativeFrame.turn hafter
      _ = (1 : Fin 4) + run.frame.turn := rfl
      _ = (1 : Fin 4) + before.frame.turn :=
        congrArg (fun j : Fin 4 => (1 : Fin 4) + j)
          (congrArg NativeFrame.turn hbefore).symm

  /- 2. The CHECKED exact last source move supplies the complete F1
     newTile; its physical +z face is evaluated by the ORIGINAL serial
     output rule, including the intrinsic gate-tag ONE. -/
  have hlastMove :=
    final_localMove before run dep ph bit first hk hsource hlast
  have hparentTile : before.tile =
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
        (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a) := by
    change before.localMove.2 = _
    exact congrArg Prod.snd hlastMove
  have hprefix :
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) =
      some (zp,.gate run.mode (uniformLaunch run.parity ph)) := by
    rw [hkey]
    rfl
  have hrawGate :=
    Tile.Construction.Passes.Delay.DepositRepairContacts.newTile_last_output
      a before.frame.turn zp
      (.gate run.mode (uniformLaunch run.parity ph))
      hprefix (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hkey).2
  rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] at hrawGate
  have hparentFace :
      before.tile zp =
        some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,
            after.frame.turn)) := by
    rw [hparentTile]
    simpa only [hparity,hturn] using hrawGate

  /- 3. The actual index-0 child direction and the original *complete*
     reader tile. No abstract receiver, handwaved inputFace, or substitution
     of renderedLU for the actual station head. -/
  obtain ⟨hchildTile,hinput⟩ :=
    actual_travel_first_lu after w p mu c hchild hfirst
  have hchildFace :=
    actual_travel_first_lu_face after w p mu c hchild hfirst
  obtain ⟨g,hrecv,hsend⟩ := hsuccessor.port
  rw [hinput] at hrecv hsend
  have hsend' : before.tile zp = some g := by
    simpa only [show zm.opposite = zp by decide] using hsend
  have hframed :
      Tile.Construction.Frames.Frozen.label after.frame.turn
          (Tile.Construction.Travel.TrvSpelling.northPortSpell
            (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
        Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) := by
    apply Option.some.inj
    calc
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) =
          after.tile zm := hchildFace.symm
      _ = some g := hrecv
      _ = before.tile zp := hsend'.symm
      _ = some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn)) :=
          hparentFace

  /- 4. Both faces are rendered in exactly after.frame.turn. Only
     NOW cancel the common rendering. No F1/plainTile identification. -/
  apply Tile.Construction.Frames.Frozen.label_injective after.frame.turn
  calc
    Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
      Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) :=
          hframed
    _ = Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p) := by
      rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
        ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

theorem false_head_of_ne_true (w : List Bool) (hne : w≠[])
    (ht : w.head?≠some true) : w.head?=some false := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons b rest => cases b <;> simp_all

/-- The remaining original DELAY-new handoff arm, for every source word
and generation. The first-bit split is internal to the proof. -/
theorem delay_new_handoff_entry
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0) :
    Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry (code := code) (hcode := hcode)
        (hseed := hseed)
      (.outgoing after) := by
  obtain ⟨ph,bit,first,hk⟩ := target_final_key before after run dep hsource htarget
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  cases hchild : after.source
  case travelStation w p mode c =>
    have hz : c.val=0 := by
      by_cases hhead : run.original.bits.head?=some true
      · exact station_true_header_column_zero before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild hhead
      · by_contra hc0
        have hn := after.nonemptyWord
        rw [hctx] at hn
        change run.original.bits≠[] at hn
        have hh := false_head_of_ne_true run.original.bits hn hhead
        have hw := congrArg RunContext.word hctx
        rw [hchild] at hw
        change w=run.word.write run.original.bits at hw
        have hbits : w.bits=run.original.bits := by rw [hw]; rfl
        have hhead' : w.bits.head?=some false := by rw [hbits]; exact hh
        have hne := false_header_lo_ne_gate mode run.mode p w.bits c.val hhead' (by omega)
        exact hne (final_station_lo_contact before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild)
    simpa only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,hchild] using And.intro hz
        hfirst
  case travelRoute w p mode key live =>
    exact (route_contact_false before after run dep ph bit first hk hsource hsuccessor
      htarget hlast hfirst w p mode key live hchild).elim
  all_goals
    have hkind := congrArg RunContext.kind hctx
    simp only [hchild,SourcePiece.context] at hkind
    cases hkind

/-- Every outgoing source handoff enters its actual run context. This
consumes all previously checked arms and the final-DELAY proof above. -/
theorem handoffEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length=1) : Tile.Construction.Passes.Cbp.MaterialStep.HandoffEntry code hcode
        hseed := by
  intro before after hsuccessor htarget hlast hfirst
  cases hsource : before.source
  case bterm w side odd ex =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.bterm_handoff_entry before after hsource
        htarget hfirst
  case lift1 w p key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.lift_handoff_entry before after hsource
        htarget hfirst
  case copy w p pass mode =>
    by_cases hp : pass.val=0
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_zero_handoff_entry before after
        hsource hp htarget hfirst
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_one_handoff_entry before after
        hsource hp
        hsuccessor htarget hlast hfirst
  case travelRoute w p mode key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.travel_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case delayIdle run ph key =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_idle_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case delayNew run dep =>
    exact delay_new_handoff_entry before after run dep hsource hsuccessor htarget hlast hfirst
  case delayTail run dep hc =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_tail_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case tdmRoute w pass mode p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdm_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case tdnRoute w pass p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdn_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  all_goals simp [hsource,SourcePiece.handoff] at htarget

end

end Tile.Construction.Passes.Delay.HandoffEntry



end

-- source: Tile.Construction.Dispatch.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

open Tile.Construction.Select.ReturnRegistration (not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The unchanged source body ends with its original two full head cells. -/
theorem phase_body_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), bodyM m = front ++
      [(Tile.Checker.TreeStock.pos (-1) 18 (-1), sourceFaces (.head 49)),
       (Tile.Checker.TreeStock.pos (-1) 18 0, sourceFaces (.head 50))] := by
  have hh : Tile.Construction.Passes.Out.BtermLiftJ.headPiece =
      Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49 ++
      [(((0, 18, -1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
          Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
           Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50))] := rfl
  refine ⟨Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
    ((Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
      (Tile.Construction.Passes.Out.BtermLiftJ.segsM m ++
          (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh 0)))), ?_⟩
  unfold bodyM
  rw [hh, List.map_append]
  simp only [List.map_cons, List.map_nil, List.append_assoc]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Dispatch.ReturnRegistration



end

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem not_pending {before after : Occurrence} (h : NotOutStation after.source) :
    ¬ PendingRefinement before after := by
  intro pending
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [PendingRefinement, ha, hb] at pending

theorem not_fan_join {before : Dispatch.Occurrence} {after : Occurrence}
    (h : NotOutStation after.source) : ¬ Dispatch.OutgoingJoin before after := by
  intro joined
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [Dispatch.OutgoingJoin, ha, hb] at joined

/-- **Same-piece ancestry.** Every earlier source index of the piece of an actual registered
non-OUT-station occurrence is an actual earlier-or-equal registration of the same piece and
frame. -/
theorem piece_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r → NotOutStation r.source →
      ∀ (k : Nat), k ≤ r.index.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = r.source ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered hnot k hk
    by_cases same : k = r.index.val
    · exact ⟨p, le_rfl, r, registered, rfl, rfl, same.symm⟩
    have positive : 0 < r.index.val := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_fan_join hnot successor.graph).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨-, -, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent (hs ▸ hnot) k (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans hs, wf.trans hf, wi⟩
        · exact (not_pending hnot refine).elim
        · omega
        · omega

/-- The framed position of a registered writer is its literal indexed source move. -/
theorem writer_position (w : Occurrence) (piece : SourcePiece) (frame : NativeFrame)
    (index : Fin (piece.moves frame.turn).length)
    (hs : w.source = piece) (hf : w.frame = frame) (hi : w.index.val = index.val) :
    w.position = frame.place ((piece.moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  subst hs hf
  simp only [hi, List.get_eq_getElem]

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute nbr_P mv_add mem_dirs blk_sub)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P_injective)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

/-- The last original COPY pass answers its actual TRAVEL launch with the
complete first reader. The query carries the COPY source's outer frame;
there is no intrinsic DELAY gate rotation at this handoff. -/
theorem copy1_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f (if mu then .T else .D)
          p.flip} := by
  have launch : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu =
      Tile.Construction.Family.F0DelayTagged.gateBase (if mu then .T else .D) p.flip := by
    change Tile.Construction.Travel.TrvRoute.trvLaunch p.flip (if mu then .T else .D) = _
    cases mu
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .D p.flip
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .T p.flip
  rw [launch, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,
    ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre f
      (if mu then .T else .D) p.flip

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

-- source: Tile.Construction.Return.RelativeExtension
section

set_option autoImplicit false

namespace Tile.Construction.Return.RelativeExtension

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.FrozenBirthContract

open Tile.Construction.Tower.RecordsOnOrderedHistory Tile.Construction.Return.OrderedMerge

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- the source analysis §7: `RelativeExtension` from `FrozenFiniteBirth`. -/
theorem relativeExtension_of_frozenBirth (clean : CleanAndRootOwnership code hcode hseed)
    (birth : FrozenFiniteBirth code hcode hseed clean) : RelativeExtension code hcode hseed := by
  intro G X c rel
  obtain ⟨J,h,io,hrank,hnode,horder⟩ := orderedMergeHistory c.history rel
  obtain ⟨raw,anc,mat,e,-⟩ := recordsOnOrderedHistory clean birth c J h io hrank hnode horder
  exact ⟨packSource clean J raw anc mat,⟨e⟩⟩

/-- Frozen finite birth with the original clean/root parameter and only
source registration still supplied by the caller. -/
theorem frozenFiniteBirth_of_sourceRegistration
    (hsrc : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    FrozenFiniteBirth code hcode hseed clean :=
  Tile.Construction.Passes.Cbp.MaterialStep.frozenFiniteBirth_of' hsrc
    (Tile.Construction.Return.EntryRecipeCover.entryRecipeCover code hcode hseed)
    (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed) clean

/-- Relative extension of the original records and unchanged simulator. -/
theorem relativeExtension_of_sourceRegistration
    (hsrc : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) : RelativeExtension code hcode hseed :=
  relativeExtension_of_frozenBirth clean (frozenFiniteBirth_of_sourceRegistration hsrc clean)

/-- Exact original relative_extension conclusion, preserving its existing
certificate, authentication, clean and attachability binders. -/
theorem relative_extension_of_sourceRegistration
    (hsrc : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (hseed : code.seed.length = 1), Tile.Construction.Tower.BirthStep.SourceRegistration code
          hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      RelativeExtension code hcode hseed :=
  fun _ _ _ _ _ _ _ _ _ code hcode _ hseed _ clean _ =>
    relativeExtension_of_sourceRegistration (hsrc code hcode hseed) clean

end

end Tile.Construction.Return.RelativeExtension



end

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

/-- Extract the actual next step of an existing checked route at any
ordinal. This is structural list recursion, with no length enumeration. -/
theorem good_at {L : Type} [DecidableEq L] (S : Tile.ATAM.System 3 L)
    (B : Finset (Position 3)) (pred : Position 3) (xs : List (PhysicalMove 3 L))
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B pred xs)
    (i : Nat) (a b : PhysicalMove 3 L)
    (current : xs[i]?=some a) (next : xs[i+1]?=some b) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B (previous pred xs i) a b := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_cons,List.length_nil] at bound
      omega
    | cons second rest =>
      change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B pred first second ∧
        Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B first.1 (second::rest) at good
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        simp only [Nat.zero_add,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at next
        subst a; subst b
        exact good.1
      | succ i =>
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 good.2 i current next

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Adjacent original bonds and source position uniqueness propagate the
assigned input from the source head. No inventory receiver law is assumed. -/
theorem chain_inputs (R : String → Direction 3 → Prop)
    (functional : Tile.Construction.Family.FOrientCore.Functional R)
    (xs : List Tile.Construction.Passes.Lift.PaintChain.SMove) (pred : Position 3)
    (unique : (pred::xs.map Prod.fst).Nodup)
        (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain xs)
    (support : ∀ m ∈ xs,∃ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d)
    (base : ∀ m,xs.head?=some m → ∀ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d →
        nbr m.1 d=pred)
    (i : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (current : xs[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy R a.2 d) :
    nbr a.1 d=previous pred xs i := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at current
      subst a
      exact base first rfl d orientation
    | succ i =>
      cases rest with
      | nil => simp at current
      | cons second rest =>
        obtain ⟨input,oriented⟩ := support first (List.mem_cons_self)
        obtain ⟨out,edge,positive⟩ := chain.1
        have off : out ≠ input := by
          intro same
          have backward : second.1=pred := edge.symm.trans (same ▸ base first rfl input oriented)
          apply (List.nodup_cons.mp unique).1
          exact List.mem_map.mpr ⟨second,by simp,backward⟩
        obtain ⟨label,face,face',restPositive⟩ :=
          (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp positive
        have nextBase : ∀ m,(second::rest).head?=some m → ∀ e,
            Tile.Construction.Family.FOrientCore.OrientedBy R m.2 e → nbr m.1 e=first.1 := by
          intro m hm e he
          simp only [List.head?_cons,Option.some.injEq] at hm
          subst m
          have backward := Tile.Construction.Family.FOrientCore.pair functional oriented he out
              label face face' off
          rw [←edge,←backward]
          exact nbr_nbr_opposite _ _
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 (List.nodup_cons.mp unique).2 chain.2
          (fun m hm => support m (List.mem_cons_of_mem _ hm)) nextBase i current

theorem station_parent_spell (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p
        b=Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [Tile.Construction.Passes.Tdm.StationParents.tdmSpell,
        Tile.Construction.Passes.Tdm.StationRef.spellM,ih]
  | _ => rfl

theorem station_head (j : Pass) (mu p b : Bool) :
    ∃ en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b).head?=some
        (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
            b en) ∧
      en.ind=Tile.Checker.TreeStock.zm ∧
      Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  refine ⟨en,List.mem_of_head? head,?_,?_,?_⟩
  · rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq,station_parent_spell,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    simp only [List.map_map,List.head?_map]
    rw [head]
    simp only [Option.map_some,Function.comp_apply,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        cell]
    rfl
  · cases native : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
    | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN,native,
                Tile.Construction.Passes.Lift.Lift1J.annotate] at head
    | cons m rest =>
      simp only [Tile.Construction.Passes.Tdn.StructJ.entsN,native,
          Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,
        Option.some.injEq] at head
      subst en
      change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3
          m.1) Tile.Construction.Passes.Lift.Lift1J.parentC=Tile.Checker.TreeStock.zm
      change Tile.Construction.Passes.Lift.Lift1J.P3 m.1=(-1,1,1) at cell
      rw [cell]
      rfl
  · simp only [Tile.Construction.Passes.Tdm.StationRef.strTileM,tile]
    rfl

attribute [local irreducible] SourcePiece.moves

/-- Construct the genuine first station occurrence from its original
word and full source tile, with the requested identity and arbitrary frame. -/
theorem first_tdm_target (word : WordVersion) (j : Pass) (mu p : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0<word.bits.length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Lift.Lift1J.Ent),
      after.source=.tdmStation word j mu p ⟨0,positive⟩ ∧
      en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p (word.bits[0]'positive) ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=f ∧ after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Frames.Frozen.tile f.turn
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive) en)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 ∧
          en.ind=Tile.Checker.TreeStock.zm ∧
      Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive) en
          Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
  let column : Fin word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.tdmStation word j mu p column
  obtain ⟨en,member,native,input,face⟩ := station_head j mu p (word.bits[0]'positive)
  have origin : columnOrigin word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive
  have head : (piece.moves f.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Frames.Frozen.tile f.turn
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive)
            en)) := by
    simp only [piece,SourcePiece.moves,shiftMoves,List.head?_map,List.map_map]
    rw [show (word.bits[column.val]'column.isLt)=(word.bits[0]'positive) from rfl,native]
    simp only [Option.map_some,Function.comp_apply,column,origin,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis;fin_cases axis <;> rfl
    · rfl
  have length : 0<(piece.moves f.turn).length := by
    cases eq : piece.moves f.turn with
    | nil => rw [eq] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref,parent,piece,f,True.intro,
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,rfl⟩
  have move : after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
      Tile.Construction.Frames.Frozen.tile f.turn (Tile.Construction.Passes.Tdm.StationRef.strTileM
          j mu p (word.bits[0]'positive) en)) := by
    change (piece.moves f.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,en,rfl,member,rfl,rfl,rfl,rfl,rfl,move,?_,input,face⟩
  change piece.producer=_
  change Position.translate (columnOrigin word.bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Generation zero retains the full handed word and its original entry
frame; neither is reconstructed from its bits. -/
theorem delay_zero_data (run : DelayRun) (zero : run.generation=0) :
    run.word=run.original ∧ run.frame=run.entryFrame ∧
      run.parity=run.entryParity ∧ run.initial=Tile.Construction.Passes.Delay.Control.initial := by
  refine ⟨?_,Tile.Construction.Passes.Out.OutgoingEnvelope.run_frame_zero run zero,?_,?_⟩
  · simp only [DelayRun.word,zero,Nat.add_zero,Tile.Construction.Passes.Delay.Word.stageRow]
  · simp only [DelayRun.parity,zero,Nat.zero_mod,ite_true]
  · simp only [DelayRun.initial,zero,Tile.Construction.Passes.Delay.Word.passStart,ite_true]

theorem first_delay_target (run : DelayRun) (zero : run.generation=0)
    (ref parent : EntryRef) (positive : 0<run.word.bits.length) :
    ∃ after : Occurrence,
      after.source=.delayStation run ⟨0,positive⟩ ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=run.entryFrame ∧
      after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
              Tile.Construction.Passes.Delay.Control.initial)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 := by
  have data := delay_zero_data run zero
  let column : Fin run.word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.delayStation run column
  have origin : columnOrigin run.word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive
  have control : Engine.stateAt (.delay run.initial) run.word.bits 0=run.initial := rfl
  have head : (piece.moves run.frame.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
              Tile.Construction.Passes.Delay.Control.initial)) := by
    simp only [piece,SourcePiece.moves]
    change ((Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits 0) (run.word.bits[0]'positive)).map
      (fun m=>(Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2))).head?=_
    rw [List.head?_map]
    apply Eq.trans (congrArg (Option.map (fun m =>
      (Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2)))
      (Tile.Construction.Arm.Parents.delay_station_head run.mode run.parity
        (Engine.stateAt (.delay run.initial) run.word.bits 0) (run.word.bits[0]'positive)))
    rw [origin,control,data.2.2.1,data.2.2.2,data.2.1]
    simp only [Option.map_some,Prod.fst,Prod.snd]
    apply congrArg some
    apply Prod.ext
    · funext axis;fin_cases axis <;> rfl
    · rfl
  have length : 0<(piece.moves run.frame.turn).length := by
    cases eq : piece.moves run.frame.turn with
    | nil => rw [eq] at head;cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref,parent,piece,run.frame,rfl,
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,rfl⟩
  have move : after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
        (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
            Tile.Construction.Passes.Delay.Control.initial)) := by
    change (piece.moves run.frame.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,data.2.1,move,?_⟩
  change Position.translate (columnOrigin run.word.bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase
          raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3) := by
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u zm = some (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
      u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q zm output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



end

-- source: Tile.Construction.Travel.TrvRouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM P headCell sh)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR)

open Tile.Construction.Passes.Tdm.RouteRegistration (previous)

theorem native_moves (p : Parity) (k : Key) (m : Nat) :
    Tile.Construction.Travel.J.trvRoute p k m =
      (P (headCell m),tail0Tile p k)::
        (bodyM m).map (fun a => (a.1,relabel (Tile.Construction.Travel.J.portSpell p k) a.2)) := by
  simp only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
      List.map_cons,List.map_map,
    Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,Function.comp_def]
  rfl

/-- Physical rendering keeps the complete original emitted source. -/
theorem source_moves (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k)) (f : Fin 4) :
    (SourcePiece.travelRoute word p mode k live).moves f=
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun a => (a.1,Tile.Construction.Frames.Frozen.tile f a.2)) := by
  simp only [SourcePiece.moves,plainTile_eq]

/-- The emitted source has its actual reset head followed by original
keyed-body roles. No bound on the word length is imposed. -/
theorem native_entry (p : Parity) (k : Key) (m : Nat) (a : StringMove)
    (member : a∈Tile.Construction.Travel.J.trvRoute p k m) :
    a.2=tail0Tile p k ∨ ∃r : Role,a.2=roleTile p k r := by
  rw [native_moves] at member
  rcases List.mem_cons.mp member with h | h
  · exact Or.inl (congrArg Prod.snd h)
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,hr⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m b hb
    right
    refine ⟨r,?_⟩
    rw [hr]
    rfl

/-- Original route cells never repeat, including the reset head that is
not part of bodyM. This is inherited from the symbolic reference route. -/
theorem native_unique (p : Parity) (k : Key) (m : Nat) :
    ((Tile.Construction.Travel.J.trvRoute p k m).map Prod.fst).Nodup := by
  have unique : ((Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst]
    exact (Tile.Construction.Passes.Out.BtermLiftJ.cellsM_nodup m).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : P (headCell m)∉(Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst]
    rintro h
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp h
    exact Tile.Construction.Passes.Out.BtermLiftJ.cellsM_off m c hc
      (by rw [Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal]; exact List.mem_cons_self)
  have all := List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append] at all
  change ((P (headCell m)::(bodyM m).map Prod.fst)++_).Nodup at all
  have cut := (List.nodup_append.mp all).1
  simpa only [native_moves,List.map_cons,List.map_map,Function.comp_def] using cut

theorem fixed_y :
    (∀c∈Tile.Construction.Passes.Out.BtermLiftJ.tailC, (2:Int)≤c.2.1) ∧
    (∀ph : Tile.Construction.Family.SelectKeyedRoute.Phase,
      ∀c∈Tile.Construction.Passes.Out.BtermLiftJ.segC ph,(2:Int)≤c.2.1) ∧
    (∀c∈Tile.Construction.Passes.Out.BtermLiftJ.headC,(2:Int)≤c.2.1) := by
  refine ⟨by decide,?_,by decide⟩
  intro ph
  cases ph <;> decide

theorem cells_y (m : Nat) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c∈Tile.Construction.Passes.Out.BtermLiftJ.cellsM m) : (2:Int)≤c.2.1 := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.cellsM,List.mem_append] at hc
  rcases hc with ht | hf | hm | hh
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.1 b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.1 .first b hb
  · obtain ⟨j,hj,hjm,b,hb,rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hm
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.1 .middle b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.2 b hb

/-- The original producer is outside the entire emitted route, including
ordinal zero. Source uniqueness therefore applies before the first move. -/
theorem producer_unique (p : Parity) (k : Key) (m : Nat) :
    (producer m::(Tile.Construction.Travel.J.trvRoute p k m).map Prod.fst).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,native_unique p k m⟩
  rw [native_moves,List.map_cons,List.map_map]
  simp only [List.mem_cons,Function.comp_def]
  rintro (h|h)
  · have y := congrFun h (1:Fin 3)
    change (1:Int)=2 at y
    omega
  · have hb : producer m∈(Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append]
      exact List.mem_append_left _ h
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hb
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hb
    have lower := cells_y m c hc
    have y := congrFun eq (1:Fin 3)
    change c.2.1=(1:Int) at y
    omega

/-- Positive original bonds and non-backtracking recover every source input
from its genuine predecessor. No whole-stock receiving claim is used. -/
theorem native_inputs (p : Parity) (k : Key) (m i : Nat) (a : StringMove)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d) :
    nbr a.1 d=previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) i := by
  apply Tile.Construction.Passes.Tdm.RouteRegistration.chain_inputs
      Tile.Construction.Travel.TrvLabelDir.RecvDir
    (fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h')
    _ _ (producer_unique p k m) (Tile.Construction.Arm.Parents.Travel.route_chain p k m)
    _ _ i a current d orientation
  · intro b hb
    rcases native_entry p k m b hb with h | ⟨r,h⟩
    · refine ⟨ym,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k
    · refine ⟨inR r,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k r
  · intro b head input oriented
    rw [native_moves,List.head?_cons] at head
    cases head
    have face := Tile.Construction.Travel.TrvComponentOrient.tail0_ym p k
    have known := (Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k).1 _ face
    have same : input=ym := by
      by_contra h
      have other := oriented.2 ym _ face (Ne.symm h)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Travel.TrvLabelDir.recvDir_functional other known)
    rw [same]
    rfl

theorem previous_nonzero {L : Type} (pred : Position 3)
    (xs : List (PhysicalMove 3 L)) (k : Nat) (nonzero : k ≠ 0) (bound : k-1<xs.length) :
    previous pred xs k=(xs[k-1]'bound).1 := by
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have hk : k<xs.length := by omega
    simp only [previous,Nat.add_sub_cancel,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]

/-- The actual occurrence has an internally recovered native input and
predecessor. The reset head and keyed roles retain complete physical tiles. -/
theorem occurrence_entry (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) :
    ∃ (a : StringMove) (d : Direction 3),
      a∈Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1) ∧
      r.localMove=(a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2) ∧
      Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d ∧
      r.inputFace=r.frame.direction d ∧
      nbr r.position (r.frame.direction d)=r.predecessorPosition := by
  let xs := Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)
  have positive : 0<word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2)) := by
    rw [source]
    exact source_moves word p mode k live r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let a := xs[r.index.val]'bound
  have lookup (i : Nat) (hi : i<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[i]'hi=
        ((xs[i]'(lt_of_lt_of_eq hi length)).1,
          Tile.Construction.Frames.Frozen.tile r.frame.turn (xs[i]'(lt_of_lt_of_eq hi
              length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[i]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hi length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2) := lookup _ _
  have member : a∈xs := List.getElem_mem bound
  obtain ⟨d,oriented⟩ : ∃d,Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d := by
    rcases native_entry p k _ a member with h | ⟨role,h⟩
    · refine ⟨ym,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k
    · refine ⟨inR role,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role
  have pred : r.predecessorLocal=previous (producer (word.bits.length-1)) xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),producer,
          Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      funext axis
      fin_cases axis <;>
        simp [headCell,sh,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          Position.translate_apply,Tile.Checker.TreeStock.pos,ym] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have aligned : nbr r.localMove.1 d=r.predecessorLocal := by
    rw [move,pred]
    exact native_inputs p k _ r.index.val a (List.getElem?_eq_getElem bound) d oriented
  refine ⟨a,d,member,move,oriented,?_,?_⟩
  · change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=_
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      d)=
      r.frame.place r.predecessorLocal
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,aligned]

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original station column is in the strict past of the actual
route occurrence, irrespective of its current ordinal or later handoff. -/
theorem station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.travelStation word p mode column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a)
      (w : Occurrence), (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.travelStation word p mode column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact route_station_writer T
    (Tile.Construction.Travel.StripWriters.travelFamily (code:=code) (hcode:=hcode) (hseed:=hseed)
        word p mode)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,
                                same,source] at entry)
    (fun before join => by
      rw [source] at join
      cases join with
      | travelReset _ _ _ c final => exact ⟨c,final,rfl⟩)
    column index

theorem station_guide_position (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.travelStation word p mode column).moves f).length,
      (((SourcePiece.travelStation word p mode column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by
      decide +kernel
  let state := Engine.stateAt (.travel mode) word.bits column.val
  let next := Tile.Construction.Travel.TrvControl.step state (word.bits[column.val]'column.isLt)
  let native := (Tile.Checker.TreeStock.pos 31 8 6,Tile.Construction.Travel.TrvGuide.guideTile p
      next i)
  have emitted : native∈Tile.Construction.Travel.TrvStation.stationPiece p state
      (word.bits[column.val]'column.isLt) := by
    unfold Tile.Construction.Travel.TrvStation.stationPiece
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    rw [point]
  have member :
      (Position.translate (columnOrigin word.bits.length column.val) native.1,
        plainTile f native.2)∈(SourcePiece.travelStation word p mode column).moves f := by
    apply List.mem_map.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,emitted,rfl⟩,rfl⟩
  obtain ⟨index,eq⟩ := List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst eq⟩

/-- The original guide cap has a genuine earlier station writer. It cannot
be the current birth, even before the route's last source atom is reached. -/
theorem guide_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live) (column : Fin word.bits.length)
    (position : r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6))=(history.placement c).position) : False := by
  obtain ⟨index,eq⟩ := station_guide_position word p mode column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := station_writer T a ha r registered word p mode k live source column
      index
  have placed := Tile.Construction.Passes.Out.OutgoingPassWriters.writer_position w
      (.travelStation word p mode column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

theorem previous_append {L : Type} (pred : Position 3)
    (xs ys : List (PhysicalMove 3 L)) (i : Nat) (bound : i≤xs.length) :
    previous pred (xs++ys) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [previous]
    rw [List.getElem?_append_left (by omega)]

theorem previous_body (p : Parity) (k : Key) (m i : Nat)
    (bound : i≤(bodyM m).length) :
    previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) (i+1)=
      previous (P (headCell m)) (bodyM m) i := by
  rw [native_moves]
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j<(bodyM m).length := by omega
    simp only [previous,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

/-- On an actual non-input face of a body role, an empty reference fibre
means blank. The original source grammar supplies every nonblank receiver. -/
theorem reference_blank (role : Role) (d : Direction 3)
    (off : d≠inR role)
    (empty : incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces role) d=∅) :
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces role d=none := by
  cases face : Tile.Construction.Family.SelectKeyedRoute.sourceFaces role d with
  | none => rfl
  | some port =>
    have actual : Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role role) d=some port := face
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role role) d port actual with
        ⟨receiver,direction⟩ | direction
    · have input := Tile.Construction.Travel.TrvComponentOrient.recvR_inPort port role receiver.symm
      exact (off (by rw [direction,input];rfl)).elim
    · have inhabited := Tile.Construction.Passes.Out.BtermLiftJ.recv_out (.role role) d port actual
        direction
      change incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces role) d={_} at inhabited
      rw [empty] at inhabited
      exact (Finset.empty_ne_singleton _ inhabited).elim

/-- The original keyed-body reference route supplies its complete geometric
mask. Its receiver law is used only for the original source Port grammar. -/
theorem body_step_mask (p : Parity) (k : Key) (m i : Nat)
    (old next : PhysicalMove 3 Tile.Construction.Family.SelectKeyedRoute.Port)
    (current : (bodyM m)[i]?=some old) (successor : (bodyM m)[i+1]?=some next) :
    ∃out,nbr old.1 out=next.1 ∧ ∀d,d≠out →
      nbr old.1 d=previous (P (headCell m)) (bodyM m) i ∨
      nbr old.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers m ∨ old.2 d=none := by
  have oldBound := (List.getElem?_eq_some_iff.mp current).1
  have nextBound := (List.getElem?_eq_some_iff.mp successor).1
  have refCurrent : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)[i]?=some old := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.getElem?_append_left oldBound]
    exact current
  have refNext : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)[i+1]?=some next := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.getElem?_append_left nextBound]
    exact successor
  have checked := Tile.Construction.Passes.Tdm.RouteRegistration.good_at
      Tile.Construction.Passes.Out.BtermLiftJ.refSys
    (Tile.Construction.Passes.Out.BtermLiftJ.blockers m) (P (headCell m)) _
        (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
      i old next refCurrent refNext
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,previous_append _ _ _ _ (by omega)]
      at checked
  obtain ⟨role,tile⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m old
      (List.mem_of_getElem? current)
  have nativeCurrent : (Tile.Construction.Travel.J.trvRoute p k m)[i+1]?=
      some (old.1,relabel (Tile.Construction.Travel.J.portSpell p k) old.2) := by
    rw [native_moves,List.getElem?_cons_succ,List.getElem?_map,current]
    rfl
  have oriented : Tile.Construction.Travel.TrvComponentOrient.Oriented
      (relabel (Tile.Construction.Travel.J.portSpell p k) old.2) (inR role) := by
    rw [tile]
    exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role
  have aligned := native_inputs p k m (i+1) _ nativeCurrent (inR role) oriented
  rw [previous_body p k m i (by omega)] at aligned
  obtain ⟨out,edge,receiver,mask⟩ := checked
  refine ⟨out,edge,?_⟩
  intro d different
  by_cases input : d=inR role
  · exact Or.inl (input ▸ aligned)
  · rcases mask d different with prior | blocked | empty
    · exact Or.inl prior
    · exact Or.inr (Or.inl blocked)
    · apply Or.inr; apply Or.inr
      rw [tile] at empty ⊢
      exact reference_blank role d input empty

/-- Source masks for the entire emitted TRAVEL route: the initial reset
head is handled on its actual two faces, followed by the symbolic body. -/
theorem native_step_mask (p : Parity) (k : Key) (m i : Nat) (old next : StringMove)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]?=some old)
    (successor : (Tile.Construction.Travel.J.trvRoute p k m)[i+1]?=some next) :
    ∃out,nbr old.1 out=next.1 ∧ ∀d,d≠out →
      nbr old.1 d=previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) i ∨
      nbr old.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers m ∨ old.2 d=none := by
  cases i with
  | zero =>
    rw [native_moves,List.getElem?_cons_zero,Option.some.injEq] at current
    subst old
    obtain ⟨suffix,body⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons m
    rw [native_moves,body,List.map_cons] at successor
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at successor
    subst next
    refine ⟨Tile.Checker.TreeStock.zp,?_,?_⟩
    · rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      change P (Tile.Construction.Passes.Out.BtermLiftJ.mv (headCell m) Tile.Checker.TreeStock.zp)=
        P ((0,2,1)+sh (m+1))
      congr 1
      simp [Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          headCell,sh,Tile.Checker.TreeStock.zp]
    · intro d off
      by_cases input : d=ym
      · exact Or.inl (by rw [input]; rfl)
      · apply Or.inr; apply Or.inr
        change (Tile.Construction.Travel.J.tail0RL d).map (Tile.Construction.Travel.J.spellRL p
            k)=none
        simp only [Tile.Construction.Travel.J.tail0RL,if_neg input,if_neg off,Option.map_none]
  | succ i =>
    rw [native_moves,List.getElem?_cons_succ,List.getElem?_map] at current successor
    obtain ⟨a,ha,heq⟩ := Option.map_eq_some_iff.mp current
    obtain ⟨b,hb,hbeq⟩ := Option.map_eq_some_iff.mp successor
    rw [←heq,←hbeq]
    obtain ⟨out,edge,mask⟩ := body_step_mask p k m i a b ha hb
    refine ⟨out,edge,?_⟩
    intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [previous_body p k m i (by have :=
                                                        (List.getElem?_eq_some_iff.mp
                                                        ha).1;omega)];exact prior)
    · exact Or.inr (Or.inl blocked)
    · exact Or.inr (Or.inr (by change (a.2 d).map (Tile.Construction.Travel.J.portSpell p k)=none;rw
                                [blank];rfl))

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem route_stop_mem_Blk (r : Occurrence) :
    r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

/-- The reset head is an actual earlier-or-current source writer even
when the parent route has not reached its terminal handoff. -/
theorem head_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (position : r.frame.place (P (headCell (word.bits.length-1)))=(history.placement c).position) :
    False := by
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := piece_index_writer T _ a ha rfl r registered
    (by rw [source];trivial) 0 (Nat.zero_le _)
  let index : Fin (r.source.moves r.frame.turn).length := ⟨0,by have := r.index.isLt;omega⟩
  have head : (r.source.moves r.frame.turn)[0]?=some
      (P (headCell (word.bits.length-1)),Tile.Construction.Frames.Frozen.tile r.frame.turn
          (tail0Tile p k)) := by
    rw [source,source_moves,native_moves]
    rfl
  have point := congrArg Prod.fst
    (Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans head))
  have placed := writer_position w r.source r.frame index ws wf wi
  rw [List.get_eq_getElem,point] at placed
  have node := (T.1 b (lt_of_le_of_lt hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

/-- Every reference blocker has an original strict-past source writer or
is an inherited strip need. No reference inventory ownership is inferred. -/
theorem blocker_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈Tile.Construction.Passes.Out.BtermLiftJ.blockers
        (word.bits.length-1))
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.blockers,List.mem_toFinset,List.mem_map]
      at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.blockersL,List.mem_cons,List.mem_map,
      List.mem_range] at member
  rcases member with head | stop | ⟨column,bound,rfl⟩
  · rw [head] at position
    exact head_not_birth T c hc a ha r registered word p mode k live source position
  · rw [stop] at position
    change r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)=(history.placement c).position
        at position
    exact fresh (position ▸ route_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r)
  · have positive : 0<word.bits.length := by
      have h := r.nonemptyWord
      rw [source] at h
      exact List.length_pos_of_ne_nil h
    have hc' : column<word.bits.length := by omega
    have coordinate : P ((0,8,6)+sh (column+1))=
        Position.translate (columnOrigin word.bits.length column)
            (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc']
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,sh,Position.translate_apply,
            Tile.Checker.TreeStock.pos] <;> ring
    rw [coordinate] at position
    exact guide_not_birth T c hc a ha r registered word p mode k live source ⟨column,hc'⟩ position

theorem occurrence_step_mask (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃out,nbr r.localMove.1 out=((r.source.moves r.frame.turn)[r.index.val+1]'more).1 ∧
      ∀d,d≠out → nbr r.localMove.1 d=r.predecessorLocal ∨
        nbr r.localMove.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers (word.bits.length-1) ∨
        r.tile (r.frame.direction d)=none := by
  let xs := Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)
  let render : StringMove → StringMove := fun a => (a.1,
                                                      Tile.Construction.Frames.Frozen.tile
                                                      r.frame.turn a.2)
  have moves : r.source.moves r.frame.turn=xs.map render := by
    rw [source]
    exact source_moves word p mode k live r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have lookup (i : Nat) (hi : i<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[i]'hi=render (xs[i]'(lt_of_lt_of_eq hi length)) := by
    have same := congrArg (fun ys : List StringMove => ys[i]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hi length),Option.map_some,Option.some.injEq] at same
    exact same
  let old := xs[r.index.val]'(lt_of_lt_of_eq r.index.isLt length)
  let next := xs[r.index.val+1]'(lt_of_lt_of_eq more length)
  have move : r.localMove=render old := lookup _ _
  have nextMove : (r.source.moves r.frame.turn)[r.index.val+1]'more=render next := lookup _ _
  have pred : r.predecessorLocal=previous (producer (word.bits.length-1)) xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      have positive : 0<word.bits.length := by
        have h := r.nonemptyWord
        rw [source] at h
        exact List.length_pos_of_ne_nil h
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),producer,
          Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      funext axis
      fin_cases axis <;>
        simp [headCell,sh,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          Position.translate_apply,Tile.Checker.TreeStock.pos,ym] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  obtain ⟨out,edge,mask⟩ := native_step_mask p k (word.bits.length-1) r.index.val old next
    (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  refine ⟨out,?_,?_⟩
  · rw [move,nextMove]
    exact edge
  · intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [move,pred];exact prior)
    · exact Or.inr (Or.inl (by rw [move];exact blocked))
    · apply Or.inr;apply Or.inr
      change r.localMove.2 (r.frame.direction d)=none
      rw [move]
      change Tile.Construction.Frames.Frozen.tile r.frame.turn old.2
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            r.frame.turn.val)) d)=none
      simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
      rw [blank]
      rfl

/-- The actual raw birth takes the unique unblocked original forward
position. Reference receivers are never used for physical ownership. -/
theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  let d := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        d)=_
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word p mode k live r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact blocker_not_birth T c hc a (hc ▸ha) r registered word p mode k live source fresh
        (nbr r.localMove.1 d) blocked (position.trans placed).symm
    · rw [physical] at blank
      rw [blank] at parentFace
      cases parentFace
  rw [position,placed,forward,edge]

/-- Positive source ordinals retain their original body role and its
true input direction; index zero remains the actual reset head. -/
theorem occurrence_role (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live)
    (positive : 0<r.index.val) :
    ∃role : Role,r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      r.inputFace=r.frame.direction (inR role) ∧
      nbr r.position (r.frame.direction (inR role))=r.predecessorPosition := by
  have lookup : ((Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
      (fun a => (a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2)))[r.index.val]?=some
          r.localMove := by
    rw [←source_moves word p mode k live r.frame.turn,←source]
    exact List.getElem?_eq_getElem r.index.isLt
  rw [List.getElem?_map] at lookup
  obtain ⟨native,emitted,eq⟩ := Option.map_eq_some_iff.mp lookup
  obtain ⟨body,role,bodyIndex,bodyTile,full⟩ :=
    Tile.Construction.Travel.TrvNoninitialReceiver.trv_route_noninitial p k (word.bits.length-1)
        r.index.val
      positive native emitted
  rw [full] at eq
  have tile : r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) :=
    (congrArg Prod.snd eq).symm
  obtain ⟨a,d,member,move,oriented,input,adjacent⟩ := occurrence_entry word p mode k live r source
  have same : a.2=roleTile p k role := Tile.Construction.Frames.Frozen.tile_injective r.frame.turn
    ((congrArg Prod.snd move).symm.trans tile)
  rw [same] at oriented
  have dir : d=inR role := by
    by_contra different
    have face := Tile.Construction.Travel.TrvComponentOrient.role_in p k role
    have wrong := oriented.2 (inR role) _ face (Ne.symm different)
    have actual := (Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role).1 _ face
    exact Direction.opposite_ne_self (inR role)
      (Tile.Construction.Travel.TrvLabelDir.recvDir_functional wrong actual)
  rw [dir] at input adjacent
  exact ⟨role,tile,input,adjacent⟩

theorem route_choice_none (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) : r.choice=none := by
  have chosen := r.choice_eq
  have zero : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=i
    rw [source]
    rfl
  rw [zero] at chosen
  cases eq : r.choice with
  | none => rfl
  | some value => rw [eq] at chosen;cases chosen

/-- The genuine indexed original next occurrence, with its full source
role and SourceSuccessor data. This does not assume a receiver law. -/
theorem serial_successor (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) (ref : EntryRef)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (role : Role),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      after.inputFace=r.frame.direction (inR role) := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  have graph : SourceGraph r after := by
    apply SourceGraph.serial r after rfl rfl rfl
    unfold ChoiceStep
    rw [route_choice_none word p mode k live r source]
    exact Or.inl rfl
  have pred : after.predecessorLocal=r.localMove.1 := by
    change (if h : r.index.val+1=0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1)=_
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  have predecessor : after.predecessorPosition=r.position := by
    change r.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [pred]
  obtain ⟨role,tile,input,adjacent⟩ := occurrence_role word p mode k live after source
      (by dsimp [after];omega)
  have adjacent' : nbr after.position after.inputFace=r.position := by
    rw [input]
    exact adjacent.trans predecessor
  have serial : Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact Tile.Construction.Arm.Parents.travelRoute_serial word p mode k live r.frame
  have linked := serial r.index.val
    (by simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.length_map] using more)
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.getElem_map] at linked
  change Tile.Construction.Intake.DeliveryLinks.SLink (r.position,r.tile)
      (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have direction : d=after.inputFace :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (edge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ bond
  refine ⟨after,role,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,tile,input⟩

/-- Actual serial births expose exactly the keyed-role whole-stock query.
The whole-stock inverse is a separate theorem, never a new caller field. -/
theorem raw_serial_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (role : Role),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction (inR role))=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Travel.J.portSpell p k
            (Tile.Construction.Travel.TrvComponentOrient.inPort role))) := by
  obtain ⟨after,role,successor,same,ref,parentEq,none,frame,move,tile,input⟩ :=
    serial_successor word p mode k live r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word p mode k live source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (Tile.Construction.Frames.Frozen.label r.frame.turn
          (Tile.Construction.Travel.J.portSpell p k
          (Tile.Construction.Travel.TrvComponentOrient.inPort role))) := by
    rw [tile,input]
    change Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role)
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          r.frame.turn.val)) (inR role))=_
    simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply,
      Tile.Construction.Travel.TrvComponentOrient.role_in,Option.map_some]
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,role,successor,ref,parentEq,none,placed,tile,stock,childFace⟩

end Tile.Construction.Travel.TrvRouteRegistration



end

-- source: Tile.Construction.Travel.TrvRouteAdmitted
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort role_in)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

/-- The literal DELAY North-LO3 boundary spelling is the framed launch label. -/
theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f =
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

/-- Whole-stock first TRAVEL reader at the actual TRAVEL launch label. -/
theorem star_first_trv (f : Fin 4) (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu))) :
    u = Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.initial
          mu) false .lu) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.trvLaunch p
          mu))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  cases mu with
  | D =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 false =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .D := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip false]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [Bool.false_eq_true, if_false]
    cases p <;> rfl
  | T =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 true =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .T := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip true]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [if_true]
    cases p <;> rfl

/-- Whole-stock first DELAY reader at the actual DELAY launch label. -/
theorem star_first_dly (f : Fin 4) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  rw [← boundary_lo3_frame mu p Tile.Construction.Passes.Delay.Control.initial f] at mem
  rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre mu p
      Tile.Construction.Passes.Delay.Control.initial f] at mem
  exact Finset.mem_singleton.mp mem

/-- Whole-stock first TDM station tile at the actual TDM LO3 launch label. -/
theorem star_first_tdm (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (member : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (input : en.ind = zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
        mu p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    rw [input]
    exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
      en)) =
      Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [input]
    fin_cases f <;> rfl
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station u stock j mu p
      b en member f
  rw [direction, query]
  exact face

/-- Whole-stock first TDN station tile at the actual TDN LO3 label. -/
theorem star_first_tdn (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j q 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3
        j q) :=
  Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 j q f u hu face

/-- The actual terminal tile of the original keyed route: the `head 50`
source face, relabelled by the actual port spelling. -/
theorem trvRoute_last (p : Parity) (k : Key) (m : Nat) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a ∧
      a.1 = pos (-1) 18 0 ∧ a.2 = roleTile p k (.head 50) := by
  obtain ⟨front, hbody⟩ := Tile.Construction.Dispatch.ReturnRegistration.phase_body_suffix m
  have hlastBody : (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast? =
      some (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)) := by
    rw [hbody, List.getLast?_append]
    simp
  have hneBody : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m ≠ [] := by
    intro hz
    rw [hz] at hlastBody
    cases hlastBody
  have hmap : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
          Tile.Construction.Travel.J.portRL)).getLast? =
      some (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
        (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) := by
    rw [List.getLast?_map, hlastBody]
    rfl
  have hout : (Tile.Construction.Travel.J.outRouteRL m).getLast? =
      some (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
        (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) := by
    unfold Tile.Construction.Travel.J.outRouteRL
    rw [← List.singleton_append, List.getLast?_append, hmap]
    rfl
  refine ⟨(pos (-1) 18 0, roleTile p k (.head 50)), ?_, rfl, rfl⟩
  unfold Tile.Construction.Travel.J.trvRoute
  rw [List.getLast?_map, hout]
  apply congrArg some
  apply Prod.ext
  · rfl
  · show Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Travel.J.portRL
          (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) =
      Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.portSpell p k)
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))
    rw [Tile.Construction.Passes.Lift.Lift1J.relabel_relabel]
    rfl

theorem rot_zm' (f : Fin 4) : rot f zm = zm := by fin_cases f <;> rfl

theorem rot_zp' (f : Fin 4) : rot f zp = zp := by fin_cases f <;> rfl

/-- Every labelled face of the actual terminal route tile is its input `zm`
or its launch `zp`; the reference route omits the reference LU. -/
theorem route_last_faces (p : Parity) (k : Key) (turn : Fin 4)
    (e : Direction 3) (L : String)
    (face : Tile.Construction.Frames.Frozen.tile turn (roleTile p k (.head 50)) e = some L) :
    e = zm ∨ e = zp := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨pi, hpi, -⟩ := Option.map_eq_some_iff.mp face
  change (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        turn.val)).symm e)).map (Tile.Construction.Travel.J.portSpell p k) =
      some pi at hpi
  obtain ⟨pi0, hpi0, -⟩ := Option.map_eq_some_iff.mp hpi
  rw [Tile.Construction.Passes.Cbp.FupLaunch.head50_faces] at hpi0
  by_cases h1 : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm e =
      Tile.Construction.Passes.Cbp.FupLaunch.zm
  · left
    have h2 := congrArg (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow turn.val)) h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2.trans (rot_zm' turn)
  · rw [if_neg h1] at hpi0
    by_cases h2 : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow turn.val)).symm e =
        Tile.Construction.Passes.Cbp.FupLaunch.zp
    · right
      have h3 := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) h2
      rw [Equiv.apply_symm_apply] at h3
      exact h3.trans (rot_zp' turn)
    · rw [if_neg h2] at hpi0
      exact absurd hpi0 (by simp)

/-- Source-side last-index data of the original route occurrence. -/
theorem source_last (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).getLast? = some a ∧
      r.position = r.frame.place a.1 ∧
      r.tile = Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn a.2 := by
  have hget : (r.source.moves r.frame.turn).getLast? = some r.localMove := by
    rw [List.getLast?_eq_getElem?,
      show (r.source.moves r.frame.turn).length - 1 = r.index.val from by omega,
      List.getElem?_eq_getElem r.index.isLt]
    rfl
  have hmoves : r.source.moves r.frame.turn =
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn
                    m.2)) := by
    rw [source]
    rfl
  rw [hmoves, List.getLast?_map] at hget
  cases hraw : (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).getLast? with
  | none => rw [hraw] at hget; cases hget
  | some a =>
    rw [hraw, Option.map_some, Option.some.injEq] at hget
    refine ⟨a, rfl, ?_, ?_⟩
    · change r.frame.place r.localMove.1 = r.frame.place a.1
      rw [← hget]
    · change r.localMove.2 = Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn a.2
      rw [← hget]

/-- The actual first TRAVEL station of the keyed handoff. -/
theorem first_trv_target (word : WordVersion) (p : Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .travel p mu⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
              (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.travelStation word p mu column
  have head : (piece.moves f.turn).head? = some
      (pos (-1) 1 1, Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map,
      Tile.Construction.Arm.Parents.Travel.station_head, Option.map_some]
    change some (Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 1),
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
        (Engine.stateAt (.travel mu) word.bits 0) (word.bits[0]'positive) .lu)) = _
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
    have zero : pos (32 * ((0 : ℕ) : ℤ)) 0 0 = (0 : Position 3) := by
      funext axis
      fin_cases axis <;> rfl
    rw [zero]
    simp only [Position.translate, zero_add]
    rfl
  have length : 0 < (piece.moves f.turn).length := by
    cases shape : piece.moves f.turn with
    | nil => rw [shape] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref, parent, piece, f, trivial,
    List.ne_nil_of_length_pos positive, ⟨0,length⟩, none, rfl⟩
  have move : after.localMove = (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    change (piece.moves f.turn)[0]'length = _
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, move, ?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0) = pos (-1) 1 0
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
  have zero : pos (32 * ((0 : ℕ) : ℤ)) 0 0 = (0 : Position 3) := by
    funext axis
    fin_cases axis <;> rfl
  rw [zero]
  funext axis
  fin_cases axis <;> rfl

/-- The reference route's last two cells are the two head cells. -/
theorem trvRoute_suffix (p : Parity) (k : Key) (m : Nat) :
    ∃ front : List (Position 3 × PhysicalTile 3 String),
      Tile.Construction.Travel.J.trvRoute p k m = front ++
        [Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
            (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
           (pos (-1) 18 (-1), Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 49))),
         Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
             (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
           (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)))] := by
  obtain ⟨front0, hbody⟩ := Tile.Construction.Dispatch.ReturnRegistration.phase_body_suffix m
  refine ⟨Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m), Tile.Construction.Travel.J.tail0RL) ::
    front0.map (fun x => Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Travel.J.spellRL p k)
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL x)), ?_⟩
  unfold Tile.Construction.Travel.J.trvRoute Tile.Construction.Travel.J.outRouteRL
  rw [hbody, List.map_cons, List.map_map, List.map_append]
  rw [List.cons_append]
  rfl

/-- The last two entries of a suffix-shaped list, at any last index. -/
theorem last_two {α : Type} (xs pre : List α) (a b : α)
    (shape : xs = pre ++ [a, b]) (i : Fin xs.length)
    (last : i.val + 1 = xs.length) :
    0 < i.val ∧ xs.get i = b ∧
      xs.get ⟨i.val - 1, by have := i.isLt; omega⟩ = a := by
  have hlen : xs.length = pre.length + 2 := by
    simp only [shape, List.length_append, List.length_cons, List.length_nil]
  have read (j : Nat) : xs[j]? = (pre ++ [a, b])[j]? :=
    congrArg (fun ys : List α => ys[j]?) shape
  have first : xs[i.val - 1]? = some a := by
    rw [read (i.val - 1), List.getElem?_append_right (by omega)]
    rw [show i.val - 1 - pre.length = 0 by omega]
    rfl
  have second : xs[i.val]? = some b := by
    rw [read i.val, List.getElem?_append_right (by omega)]
    rw [show i.val - pre.length = 1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at second
  rw [List.getElem?_eq_getElem (by omega)] at first
  exact ⟨by omega, Option.some.inj second, Option.some.inj first⟩

/-- The actual occurrence's move list ends in the two head cells. -/
theorem source_suffix (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live) :
    ∃ (front : List (Position 3 × PhysicalTile 3 String))
      (tx ty : PhysicalTile 3 String),
      r.source.moves r.frame.turn = front ++ [(pos (-1) 18 (-1), tx), (pos (-1) 18 0, ty)] := by
  obtain ⟨front0, hfront⟩ := trvRoute_suffix p k (word.bits.length-1)
  let ex : Position 3 × PhysicalTile 3 String :=
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
      (pos (-1) 18 (-1), Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 49)))
  let ey : Position 3 × PhysicalTile 3 String :=
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
      (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)))
  refine ⟨front0.map (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile
                                  r.frame.turn m.2)),
    Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn ex.2,
    Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn ey.2, ?_⟩
  have hmoves : r.source.moves r.frame.turn =
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn
                    m.2)) := by
    rw [source]
    rfl
  rw [hmoves, hfront, List.map_append, List.map_cons]
  simp only [List.map_cons, List.map_nil, ex, ey, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The actual terminal route occurrence sits on the second head cell and its
declared predecessor is the first one. -/
theorem source_last_positions (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove.1 = pos (-1) 18 0 ∧
      r.predecessorPosition = r.frame.place (pos (-1) 18 (-1)) := by
  obtain ⟨front, tx, ty, hsuffix⟩ := source_suffix r word p mode k live source
  obtain ⟨hnonzero, hlastMove, hpredMove⟩ := last_two (r.source.moves r.frame.turn) front
    ((pos (-1) 18 (-1)), tx) ((pos (-1) 18 0), ty) hsuffix r.index last
  constructor
  · rw [show r.localMove = (r.source.moves r.frame.turn).get r.index from rfl, hlastMove]
  · change r.frame.place r.predecessorLocal = r.frame.place (pos (-1) 18 (-1))
    rw [Occurrence.predecessorLocal, dif_neg (by omega)]
    rw [show (r.source.moves r.frame.turn)[r.index.val - 1]'_
        = (r.source.moves r.frame.turn).get
          ⟨r.index.val - 1, by have := r.index.isLt; omega⟩ from rfl, hpredMove]

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Shared successor assembly for the actual first station of the next
component: only its frame, index, parent, first move and received face enter. -/
theorem terminal_successor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (after : Occurrence)
    (hframe : after.frame = r.frame.shift (pos 0 17 0))
    (hindex : after.index.val = 0) (hchoice : after.choice = none)
    (hparent : after.parent = r.ref)
    (hmove : after.localMove.1 = pos (-1) 1 1)
    (hpred : after.predecessorLocal = pos (-1) 1 0)
    (hand : r.source.handoff r.frame = some (.outgoing after.source.context after.frame))
    (rpos : r.position = r.frame.place (pos (-1) 18 0))
    (lab : String) (hchild : after.tile zm = some lab)
    (hparentface : r.tile zm.opposite = some lab) :
    SourceSuccessor r after ∧ after.position = nbr r.position zp := by
  have hturn : after.frame.turn = r.frame.turn := by rw [hframe]; rfl
  have afterPos : after.position = nbr r.position zp := by
    change after.frame.place after.localMove.1 = _
    rw [hmove, hframe, Tile.Construction.Tower.PredSeams.frame_shift_place, rpos,
      ← Tile.Construction.Travel.HandoffSeams.turn_zp r.frame.turn,
          Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterPred : after.predecessorPosition = r.position := by
    change after.frame.place after.predecessorLocal = _
    rw [hpred, hframe, Tile.Construction.Tower.PredSeams.frame_shift_place, rpos]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterInput : after.inputFace = zm := by
    change after.frame.direction
      (Tile.Construction.Select.Select.routeDirection after.localMove.1 after.predecessorLocal) = _
    rw [hmove, hpred]
    have hdir : Tile.Construction.Select.Select.routeDirection (pos (-1) 1 1) (pos (-1) 1 0) =
        zm := by
      decide +kernel
    rw [hdir, hframe]
    exact Tile.Construction.Travel.HandoffSeams.turn_zm r.frame.turn
  refine ⟨⟨?_, hparent, afterPred.symm, ?_, ?_⟩, afterPos⟩
  · exact SourceGraph.handoff r after hand last hindex hchoice
  · rw [afterInput, afterPos]
    exact nbr_nbr_opposite _ _
  · refine ⟨lab, ?_, ?_⟩
    · rw [afterInput]; exact hchild
    · rw [afterInput]; exact hparentface

/-- The TDN station LU tile is the receiver's `firstLO3` tile, for every read bit. -/
theorem tdn_lu_first (j : Tile.Construction.Passes.Tdn.Core.Pass) (q b : Bool) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j q b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q := by
  funext e
  simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,
      Tile.Construction.Passes.Lift.Lift1J.readerTileL, Tile.Construction.Passes.Tdm.North.tile2,
    Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3]
  split_ifs <;> rfl

attribute [local irreducible] SourcePiece.moves

/-- The actual first TDN station of the keyed handoff. -/
theorem first_tdn_target' (word : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .tdn j q⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
            (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.tdnStation word j q column
  have origin : columnOrigin word.bits.length 0 = pos 0 0 0 := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
    funext axis
    fin_cases axis <;> rfl
  have head : (piece.moves f.turn).head? = some (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map, List.map_map]
    rw [show (word.bits[column.val]'column.isLt) = (word.bits[0]'positive) from rfl,
      Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head]
    simp only [Option.map_some, Function.comp_apply, column, origin,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, tdn_lu_first]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  have length : 0 < (piece.moves f.turn).length := by
    cases shape : piece.moves f.turn with
    | nil => rw [shape] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref, parent, piece, f, trivial,
    List.ne_nil_of_length_pos positive, ⟨0,length⟩, none, rfl⟩
  have move : after.localMove = (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) := by
    change (piece.moves f.turn)[0]'length = _
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, move, ?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0) = pos (-1) 1 0
  rw [origin]
  funext axis
  fin_cases axis <;> rfl

/-- **The original terminal receiver of the TRAVEL route.**  The last route
move hands to the first station of the next component chosen by the actual
terminal key, with its full word, parity, frame and reader tile. -/
theorem raw_trv_route_terminal {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits ≠ [] := by
    simpa only [source, SourcePiece.context] using r.nonemptyWord
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  let f' : NativeFrame := r.frame.shift (pos 0 17 0)
  let w' : WordVersion := word.write (SourcePiece.travelRoute word p mode k live).output
  have hbits : w'.bits.length = word.bits.length := by
    change (Engine.output (.travel mode) word.bits).length = word.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  obtain ⟨hhand, -, hhead, hlink⟩ :=
    Tile.Construction.Travel.HandoffSeams.travel_next_seam_fixed word p mode k live r.frame hL
  obtain ⟨aRaw, haRaw, rposA, rtileA⟩ := source_last r word p mode k live source last
  obtain ⟨aRaw', haRaw', hposA, htileA⟩ := trvRoute_last p k (word.bits.length-1)
  have hsame : aRaw = aRaw' := Option.some.inj (haRaw.symm.trans haRaw')
  rw [hsame] at rposA rtileA
  have rpos : r.position = r.frame.place (pos (-1) 18 0) := by rw [rposA, hposA]
  have rtileEq : r.tile = Tile.Construction.Frames.Frozen.tile r.frame.turn
      (roleTile p k (.head 50)) := by
    rw [rtileA, htileA, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  have launchFace : r.tile zp = some (Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    rw [rtileA, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
        Tile.Construction.Frames.Frozen.tile_apply,
      show (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm zp = zp from by
        generalize r.frame.turn = t
        fin_cases t <;> rfl,
      (Tile.Construction.Travel.HandoffSeams.reference_forces_zp p k (word.bits.length-1) aRaw'
          haRaw').2,
      Option.map_some]
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile e at positive
  obtain ⟨lab, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have eCase : e = zm ∨ e = zp := by
    refine route_last_faces p k r.frame.turn e lab ?_
    rw [← rtileEq]
    exact parentFace
  have eZp : e = zp := by
    rcases eCase with h | h
    · exfalso
      obtain ⟨-, hpredPos⟩ := source_last_positions r word p mode k live source last
      apply fresh
      rw [position, h]
      have hpc : nbr r.position zm = r.predecessorPosition := by
        rw [hpredPos, rpos, ← Tile.Construction.Travel.HandoffSeams.turn_zm r.frame.turn,
          Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        funext axis
        fin_cases axis <;> rfl
      rw [hpc]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    · exact h
  have positionZp : (history.placement c).position = nbr r.position zp := by
    rw [position, eZp]
  have labEq : lab = Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
    rw [eZp] at parentFace
    exact Option.some.inj (parentFace.symm.trans launchFace)
  have childFaceZm : (history.placement c).tile zm =
      some (Tile.Construction.Frames.Frozen.label r.frame.turn
          (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    show (history.placement c).tile zp.opposite = _
    rw [eZp] at childFace
    rw [childFace, labEq]
  have parentFaceZp : r.tile zm.opposite = some (Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    show r.tile zp = _
    exact launchFace
  cases k with
  | contD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.contD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.nextD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | contT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.contT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.nextT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayD =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
        (⟨w', f', Tile.Construction.Travel.TrvRoute.delayMode .D, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.delayD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile =
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .D) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      refine star_first_dly f'.turn p.flip (Tile.Construction.Travel.TrvRoute.delayMode .D)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .D) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.delayD live source last after hframe hidx hchoice
          hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayT =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
        (⟨w', f', Tile.Construction.Travel.TrvRoute.delayMode .T, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.delayT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile =
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .T) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      refine star_first_dly f'.turn p.flip (Tile.Construction.Travel.TrvRoute.delayMode .T)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .T) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.delayT live source last after hframe hidx hchoice
          hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmD =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target w' 0
        (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool f' (.birth (history.rank c))
            r.ref hL'
    have hbool : Tile.Construction.Travel.TrvRoute.boolParity p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.tdmD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
          Tile.Construction.Travel.TrvKey.Mode.D = _
      unfold Tile.Construction.Travel.TrvRoute.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : Tile.Construction.Passes.Tdm.Core.Pass =>
        Tile.Construction.Passes.Tdm.North.lo q (Tile.Construction.Travel.TrvRoute.tdmMode
            Tile.Construction.Travel.TrvKey.Mode.D)
          (Tile.Construction.Passes.Delay.Control.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdmD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmT =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target w' 0
        (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool f' (.birth (history.rank c))
            r.ref hL'
    have hbool : Tile.Construction.Travel.TrvRoute.boolParity p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.tdmT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
          Tile.Construction.Travel.TrvKey.Mode.T = _
      unfold Tile.Construction.Travel.TrvRoute.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : Tile.Construction.Passes.Tdm.Core.Pass =>
        Tile.Construction.Passes.Tdm.North.lo q (Tile.Construction.Travel.TrvRoute.tdmMode
            Tile.Construction.Travel.TrvKey.Mode.T)
          (Tile.Construction.Passes.Delay.Control.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdmT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn0 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 0 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 0 p.flip.toBool) := by
      refine star_first_tdn 0 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 1 =
          Tile.Construction.Passes.Tdn.Core.lo 0 p.flip.toBool 3
      rw [show (1 : Nat) = (0 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (0 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 0 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn0 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn1 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 3 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 3 p.flip.toBool) := by
      refine star_first_tdn 3 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 4 =
          Tile.Construction.Passes.Tdn.Core.lo 3 p.flip.toBool 3
      rw [show (4 : Nat) = (3 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (3 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 3 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn1 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn3 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 9 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 9 p.flip.toBool) := by
      refine star_first_tdn 9 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 10 =
          Tile.Construction.Passes.Tdn.Core.lo 9 p.flip.toBool 3
      rw [show (10 : Nat) = (9 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (9 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 9 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn3 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Travel.TrvRouteRegistration (raw_serial_receiver)

/-- Complete original TRAVEL-route source registration: every serial move
retains its actual registered source and every terminal move retains its
actual full first station of the key-selected next component. -/
theorem raw_trv_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live) :
    Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c hc) := by
  have finish (after : Occurrence) (successor : SourceSuccessor r after)
      (ref : after.ref=.birth (history.rank c)) (parentEq : after.parent=r.ref)
      (none : after.choice=none)
      (node : ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile)) : Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
            hc) := by
    have binding := (Tile.Construction.Tower.BirthStep.prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (Tile.Construction.Tower.BirthStep.prevOf T c hc) parent
        (.outgoing after)
      node.symm (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_
          ?_ ?_
    · change after.parent=.birth (history.rank a)
      exact parentEq.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.outgoing r after successor
    · intro d hd
      cases hd
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · obtain ⟨after, role, successor, ref, parentEq, none, position, tile, stock, face⟩ :=
      Tile.Construction.Travel.TrvRouteRegistration.raw_serial_receiver T c hc a ha parent r
          registered
        word p mode k live source more
    have received := star_role p k role (history.placement c).tile stock r.frame.turn face
    exact finish after successor ref parentEq none
      (Prod.ext position (received.trans tile.symm))
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have bound := r.index.isLt
      omega
    obtain ⟨after, successor, ref, parentEq, none, node⟩ :=
      raw_trv_route_terminal T c hc a ha parent r registered word p mode k live source last
    exact finish after successor ref parentEq none node

end Tile.Construction.Travel.TrvRouteAdmitted



end

-- source: Tile.Construction.Travel.SourceRegistrationTotal
section

set_option autoImplicit false

namespace Tile.Construction.Travel.SourceRegistrationTotal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- DS1's exact endpoint shape (with `finish`/`history` implicit, as in the
TASK-TRV-ROUTE-ADMITTED signature) yields the group definitionally.  This
pins the interface: the moment DS1's `raw_trv_route_admitted` lands, the
unconditional theorem is
`sourceRegistration_of_trv Tile.Construction.Travel.TrvRouteAdmitted.raw_trv_route_admitted`. -/
theorem trvRouteGroup_of_raw
    (h : ∀ {finish : (simulator code hcode hseed).State}
      {history : SourceHistory code hcode hseed finish}
      (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
      (c : history.NonseedOccurrence) (hc : history.rank c = N)
      (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (parent : (raw.parent c).atom.ref = .birth (history.rank a))
      (r : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
      (registered : (prevOf T c hc a ha).source = .outgoing r)
      (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
      (p : Tile.Construction.Passes.Delay.Control.Parity)
          (mode : Tile.Construction.Travel.TrvKey.Mode)
      (k : Tile.Construction.Travel.TrvKey.Key)
      (live : Tile.Construction.Travel.TrvControl.finalKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
            some (.live k))
      (source : r.source = .travelRoute word p mode k live),
      Admitted raw c (prevOf T c hc)) :
    TrvRouteGroup code hcode hseed :=
  fun st hist raw N T c hc a ha parent r registered word p mode k live source =>
    h raw T c hc a ha parent r registered word p mode k live source

/-- **The original `SourceRegistration`, unconditionally**: the TRV-route group
is `Tile.Construction.Travel.TrvRouteAdmitted.raw_trv_route_admitted`. -/
theorem sourceRegistration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : SourceRegistration code hcode hseed :=
  sourceRegistration_of_trv
    (trvRouteGroup_of_raw Tile.Construction.Travel.TrvRouteAdmitted.raw_trv_route_admitted)

end Tile.Construction.Travel.SourceRegistrationTotal



end

-- source: Tile.Construction.Platform.PointwiseUniversalReduction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Stage 6 given-certificate relative extension,
`docs/r5-m3-proof.md:122–144`, now produced from the same original
`SourceRegistration`. The former ledger conclusion is unchanged. -/
theorem relative_extension_proof :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      RelativeExtension code hcode hseed :=
  Tile.Construction.Return.RelativeExtension.relative_extension_of_sourceRegistration
    Tile.Construction.Travel.SourceRegistrationTotal.sourceRegistration

end

end Tile.Construction.Platform.PointwiseUniversalReduction



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Platform in
open Tile.Construction.Platform.PointwiseUniversalReduction in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
theorem solution :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      RelativeExtension code hcode hseed :=
  @Tile.Construction.Platform.PointwiseUniversalReduction.relative_extension_proof
end
