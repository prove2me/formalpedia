-- Prove2me | solution 1 for Tile.Construction.Passes.Out.OutgoingStationChain.route_station_writer
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:13:10.810981+00:00
-- url     : https://prove2.me/submissions/99248d7b-d13f-45f0-9d63-cd57c8334b1e

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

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

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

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

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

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

end Tile.Construction.Passes.Delay.Generation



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

end

end Tile.Construction.Tower.PredSeams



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

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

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

end

end Tile.Construction.Arm.Parents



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

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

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

/-- **Join ancestry.** An actual registered index-zero non-entry occurrence of a
non-OUT-station piece was entered by a source join from an actual earlier completed piece in the
same frame. -/
theorem join_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source) (zero : r.index.val = 0)
    (notEntry : ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      PieceJoin b.source r.source ∧ b.frame = r.frame ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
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
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · exact ⟨parent, earlier, previous, hparent, join, frame, last⟩
      · exact (notEntry (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor target last first)).elim

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Out.OutgoingStationChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Station chain.** -/
theorem station_chain_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L) :
    ∀ (n : Nat) (c : Fin L), c.val = n →
      ∀ (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence), (T.1 p hp).source = .outgoing r → r.source = S.st c →
      ∀ (c' : Fin L) (k : Nat),
        (c'.val < c.val ∧ k < ((S.st c').moves r.frame.turn).length) ∨
          (c' = c ∧ k ≤ r.index.val) →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc p hp r registered piece c' k bound
    rcases bound with ⟨less, hk⟩ | ⟨rfl, hk⟩
    · obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut c) 0 (Nat.zero_le _)
      have pos : 0 < c.val := by omega
      obtain ⟨a1, ha1, b, h1, join, f1, last⟩ :=
        join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ piece ▸ S.notOut c) i0
          (S.notEntry c r0 (s0.trans piece) pos)
      obtain ⟨c'', hc'', hb⟩ := S.join c b.source (by rw [← piece, ← s0]; exact join) pos
      have bound : (c'.val < c''.val ∧ k < ((S.st c').moves b.frame.turn).length) ∨
          (c' = c'' ∧ k ≤ b.index.val) := by
        by_cases lt : c'.val < c''.val
        · exact Or.inl ⟨lt, by rw [f1, f0]; exact hk⟩
        · have eq : c' = c'' := Fin.ext (by omega)
          subst eq
          refine Or.inr ⟨rfl, ?_⟩
          have hl : (b.source.moves b.frame.turn).length = ((S.st c').moves
              r.frame.turn).length := by
            rw [hb, f1, f0]
          omega
      obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        ih c''.val (by omega) c'' rfl a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b h1 hb
          c' k bound
      exact ⟨a, le_trans ha (le_trans (le_of_lt ha1) ha0), w, hw, ws, wf.trans (f1.trans f0), wi⟩
    · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut _) k hk
      exact ⟨a, ha, w, hw, ws.trans piece, wf, wi⟩

/-- **Route after the stations.** A registered route occurrence whose piece is entered (at
index zero, not as a stage entry) only by a join from the completed last station column has
actual earlier registrations of every index of every station column, in its frame. -/
theorem route_station_writer_proof {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source)
    (notEntry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source → ∃ c : Fin L, c.val + 1 = L ∧ b = S.st c)
    (c' : Fin L) (k : Fin ((S.st c').moves r.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (w : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing w ∧
      w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k.val := by
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl r registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join, f1, last⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0 (notEntry r0 s0)
  obtain ⟨c, hcL, hb⟩ := rjoin b.source (by rw [← s0]; exact join)
  have bound : (c'.val < c.val ∧ k.val < ((S.st c').moves b.frame.turn).length) ∨
      (c' = c ∧ k.val ≤ b.index.val) := by
    by_cases lt : c'.val < c.val
    · exact Or.inl ⟨lt, by rw [f1, f0]; exact k.isLt⟩
    · have eq : c' = c := Fin.ext (by have := c'.isLt; omega)
      subst eq
      refine Or.inr ⟨rfl, ?_⟩
      have hl : (b.source.moves b.frame.turn).length = ((S.st c').moves r.frame.turn).length := by
        rw [hb, f1, f0]
      have := k.isLt
      omega
  obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
    station_chain_writer T S c.val c rfl a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b h1 hb
      c' k.val bound
  exact ⟨a, lt_of_le_of_lt ha (lt_of_lt_of_le ha1 ha0), w, hw, ws, wf.trans (f1.trans f0), wi⟩

end Tile.Construction.Passes.Out.OutgoingStationChain



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.OutgoingStationChain in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Passes.Out.OutgoingPassWriters in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source)
    (notEntry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source → ∃ c : Fin L, c.val + 1 = L ∧ b = S.st c)
    (c' : Fin L) (k : Fin ((S.st c').moves r.frame.turn).length),
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (w : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing w ∧
      w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k.val :=
  @Tile.Construction.Passes.Out.OutgoingStationChain.route_station_writer_proof
end
