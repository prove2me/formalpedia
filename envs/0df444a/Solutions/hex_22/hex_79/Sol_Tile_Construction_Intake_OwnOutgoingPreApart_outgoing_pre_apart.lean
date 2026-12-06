-- Prove2me | solution 1 for Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:13:38.52811+00:00
-- url     : https://prove2.me/submissions/239cc58f-6d62-40b8-a16c-344bd4dff9ec

import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_70.hex_a1.Thm_Tile_Construction_Intake_ProspectiveWordCoupling_prospective_chosen_decoded
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_7c.hex_4c.Thm_Tile_Construction_Arm_TightLeg_at_source_tight
import Theorems.hex_68.hex_bf.Thm_Tile_Construction_Intake_OwnOutgoingPreApart_fan_apart_transfer
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_f1.hex_8a.Thm_Tile_Construction_Intake_DeliveryRootBox_delivery_rpt
import Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

end Tile.Geometry.Segments



end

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

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

end Tile.Geometry.Shear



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

theorem outsBefore_le_last (w : List Bool) (g : ℕ) (hg : g ≤ phasePass (w.length - 1)) :
    outsBefore g ≤ w.length - 1 := by
  unfold phasePass outsBefore at *; omega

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

/-- **The stage stops exactly at pass `p_{L-1}`.**  Every earlier pass exposes
a continuing key (idle, or a non-final deposit); pass `p_{L-1}` exposes the
final deposit of the header bit `1`.  The stage has `delayPasses L` passes. -/
theorem stage_stop (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ g < phasePass (w.length - 1), ∃ ph,
      passKey w g = .idle ph ∨ ∃ b f, passKey w g = .deposit ph b f false) ∧
    passKey w (phasePass (w.length - 1)) =
      .deposit (phasePass (w.length - 1) % 32) true false true := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  constructor
  · intro g hg
    by_cases hout : phasePass (outsBefore g) = g
    · have hm : outsBefore g < w.length - 1 := by
        have := outsBefore_le_last w g hg.le
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact h
        · exfalso; rw [h] at hout; omega
      have hk := hdep (outsBefore g) (by omega)
      rw [hout] at hk
      have hd : decide (outsBefore g = w.length - 1) = false := decide_eq_false (by omega)
      rw [hd] at hk
      exact ⟨g % 32, Or.inr ⟨_, _, hk⟩⟩
    · exact ⟨g % 32, Or.inl (hidle g hg.le hout)⟩
  · have := hdep (w.length - 1) (by omega)
    rw [this]
    have h0 : w.length - 1 - (w.length - 1) = 0 := by omega
    have hm0 : decide (w.length - 1 = 0) = false := decide_eq_false (by omega)
    rw [h0, ← List.head?_eq_getElem?, hw, hm0]
    simp

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Travel.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl

@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl

@[simp] theorem kind_dS (x : Bool) : kind (dS x) = .D := by cases x <;> rfl

theorem runQ_cons (q : Q) (s : Sym) (l : List Sym) :
    runQ q (s :: l) = ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2) := rfl

theorem cbSyms_append (a b : List Ctr) : cbSyms (a ++ b) = cbSyms a ++ cbSyms b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [cbSyms, ih]

theorem postSafe_append {l₁ l₂ : List Sym} (h₁ : PostSafe l₁) (h₂ : PostSafe l₂) :
    PostSafe (l₁ ++ l₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem postSafe_ctr (c : Ctr) : PostSafe (ctrSyms c) := by
  induction c with
  | nil => intro s hs; simp [ctrSyms] at hs
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    intro s hs
    simp only [ctrSyms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp
    · simp
    · exact ih s hs

theorem postSafe_sS_false : PostSafe [sS false] := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

/-- `post` copies a post-safe list. -/
theorem run_post (k : Key) (l r : List Sym) (h : PostSafe l) :
    runQ (.post k) (l ++ r) = (l ++ (runQ (.post k) r).1, (runQ (.post k) r).2) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    have ht : PostSafe l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : stepQ (.post k) s = (s, .post k) := by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [stepQ]
      cases hk : kind s <;> simp_all
    rw [List.cons_append, runQ_cons, hstep, ih ht]
    rfl

/-- `fin` copies everything. -/
theorem run_fin (k : Key) (l : List Sym) : runQ (.fin k) l = (l, .fin k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [runQ, stepQ, ih]

theorem run_post_tail (k : Key) (tl : List Sym) (h : TailOK tl) :
    runQ (.post k) tl = (tl, .fin k) := by
  obtain ⟨r, rest, rfl, hr⟩ := h
  rw [run_post k r _ hr, runQ_cons]
  simp [stepQ, run_fin]

theorem step_pre_bit (st : Mode) (n : ℕ) (b : Bool) :
    stepQ (.pre st n) (bitS b) = (bitS b, .pre st n) := by cases b <;> rfl

theorem step_dec0 (idx : ℕ) (bor nz b : Bool) :
    stepQ (.dec idx bor false nz) (bitS b) = (bitS b, .dec idx bor true nz) := by
  cases b <;> rfl

theorem step_dec1 (idx : ℕ) (bor nz a : Bool) :
    stepQ (.dec idx bor true nz) (bitS a) =
      (bitS (if bor then !a else a), .dec idx (bor && !a) false (nz || if bor then !a else a)) := by
  cases a <;> cases bor <;> rfl

theorem step_term0 (idx : ℕ) (b : Bool) :
    stepQ (.term idx false) (bitS b) = (bitS b, .term idx true) := by cases b <;> rfl

theorem step_term1 (idx : ℕ) :
    stepQ (.term idx true) (bitS false) = (bitS false, .term idx false) := rfl

theorem step_scan0 (k : PK) (nz b : Bool) :
    stepQ (.scan k false nz) (bitS b) = (bitS b, .scan k true nz) := by
  cases b <;> cases nz <;> rfl

theorem step_scan1 (k : PK) (nz a : Bool) :
    stepQ (.scan k true nz) (bitS a) = (bitS a, .scan k false (nz || a)) := by
  cases a <;> cases nz <;> rfl

/-- The `pre` phase skips unstarred counters. -/
theorem run_pre (st : Mode) (cnt : ℕ) (cs : List Ctr) (r : List Sym)
    (hc : cnt + cs.length ≤ 15) :
    runQ (.pre st cnt) (cbSyms cs ++ r) =
      (cbSyms cs ++ (runQ (.pre st (cnt + cs.length)) r).1,
        (runQ (.pre st (cnt + cs.length)) r).2) := by
  induction cs generalizing cnt with
  | nil => rfl
  | cons c cs ih =>
    have hbits : ∀ (d : Ctr) (r' : List Sym) (n : ℕ),
        runQ (.pre st n) (ctrSyms d ++ r') = (ctrSyms d ++ (runQ (.pre st n) r').1,
          (runQ (.pre st n) r').2) := by
      intro d r' n
      induction d with
      | nil => rfl
      | cons x d ihd =>
        obtain ⟨b, a⟩ := x
        simp only [ctrSyms, List.cons_append, runQ_cons, step_pre_bit, ihd]
    simp only [List.length_cons] at hc
    have hlt : ¬ 15 < cnt + 1 := by omega
    simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons, stepQ, kind_sS, hlt,
      if_false, sS_a4, Bool.not_false, if_true]
    rw [hbits, ih (cnt + 1) (by omega)]
    simp only [List.length_cons]
    rw [show cnt + 1 + cs.length = cnt + (cs.length + 1) by omega]

/-- The `dec` phase decrements a counter. -/
theorem run_dec (idx : ℕ) (c : Ctr) (bor nz : Bool) (r : List Sym) :
    runQ (.dec idx bor false nz) (ctrSyms c ++ r) =
      (ctrSyms (decGo bor c).1 ++
          (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).1,
        (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).2) := by
  induction c generalizing bor nz with
  | nil => simp [ctrSyms, decGo, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_dec0, step_dec1, decGo, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The `term` phase copies a zero counter. -/
theorem run_term (idx : ℕ) (c : Ctr) (hz : anyW c = false) (r : List Sym) :
    runQ (.term idx false) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.term idx false) r).1, (runQ (.term idx false) r).2) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [anyW, Bool.or_eq_false_iff] at hz
    obtain ⟨ha, hc⟩ := hz
    subst ha
    simp only [ctrSyms, List.cons_append, runQ_cons, step_term0, step_term1, ih hc]

/-- The `scan` phase copies a counter and records a nonzero working digit. -/
theorem run_scan (k : PK) (c : Ctr) (nz : Bool) (r : List Sym) :
    runQ (.scan k false nz) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.scan k false (nz || anyW c)) r).1,
        (runQ (.scan k false (nz || anyW c)) r).2) := by
  induction c generalizing nz with
  | nil => simp [ctrSyms, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_scan0, step_scan1, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The unstarred counters after the current one, then the separator `S`,
start with an unmarked `S` followed by post-safe symbols. -/
theorem cb_sep (cs : List Ctr) (tl : List Sym) :
    ∃ m, cbSyms cs ++ sS false :: tl = sS false :: (m ++ tl) ∧ PostSafe m := by
  induction cs with
  | nil => exact ⟨[], rfl, fun s hs => by simp at hs⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨ctrSyms c ++ sS false :: m, ?_, ?_⟩
    · simp only [cbSyms, List.cons_append, List.append_assoc, hm]
    · exact postSafe_append (postSafe_ctr c)
        (postSafe_append (l₁ := [sS false]) postSafe_sS_false hs)

theorem run_head (μ : Mode) (x y : Bool) (r : List Sym) :
    runQ (.d μ false) ([dS x, dS y] ++ r) =
      ([dS x, dS y] ++ (runQ (.pre μ 0) r).1, (runQ (.pre μ 0) r).2) := by
  simp [runQ, stepQ]

/-- **A `D`-mode pass**: on the starred counter `c` (index `|pre| + 1 ≤ 15`)
with no final borrow (value `≥ 1`), the pass writes the decremented counter
and ends with `contD` if the result is nonzero, `contT` if it is zero. -/
theorem dec_pass (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (hpre : pre.length < 15) (hb : (decGo true c).2 = false) (htl : TailOK tl) :
    runQ (.d .D false) (trvWord x y pre c post tl) =
      (trvWord x y pre (decGo true c).1 post tl,
        .fin (if anyW (decGo true c).1 then .contD else .contT)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .D x y, run_pre .D 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_dec, hm, runQ_cons]
  simp only [stepQ, kind_sS, hb, Bool.false_or, sS_a4, Bool.or_false, if_false,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, hm]

/-- **A `T`-mode pass ending the stage at a TDN key**: on a zero counter whose
program key is `tdn*`, the pass erases the star and ends with that key. -/
theorem term_pass_tdn (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = true) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c post tl) =
      (trvWord0 x y pre c post tl, .fin (exitKey k false)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz, hm, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn, if_true,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord0, hm]

/-- **A `T`-mode pass moving to the next counter**: on a zero counter whose
program key `k` is not a TDN key, the pass erases the star, stars the next
counter `c'`, and ends with `exitKey k (c' ≠ 0)`. -/
theorem term_pass_move (x y : Bool) (pre : List Ctr) (c c' : Ctr) (post : List Ctr)
    (tl : List Sym) (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = false) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c (c' :: post) tl) =
      (trvWord x y (pre ++ [c]) c' post tl, .fin (exitKey k (anyW c'))) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz]
  simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn,
    Bool.false_eq_true]
  rw [run_scan, hm, runQ_cons]
  simp only [stepQ, kind_sS, if_false, Bool.false_or, Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, cbSyms_append, cbSyms, hm]

/-- **Binary decrement**: a counter of value `1 ≤ x < 2^w` decrements to the
counter of value `x - 1`, with no final borrow. -/
theorem decGo_ctrOf (pb : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x < 2 ^ pb.length) :
    decGo true (ctrOf pb x) = (ctrOf pb (x - 1), false) := by
  induction pb generalizing x with
  | nil => simp at h2; omega
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at h2
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hq : 1 ≤ x / 2 := by omega
      have hb : (x % 2 == 1) = false := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = true := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 - 1 := by omega
      simp only [ctrOf, decGo, hb, Bool.not_false, Bool.and_self, if_true, e1, e2]
      rw [ih (x / 2) hq (by omega)]
    · have hb : (x % 2 == 1) = true := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = false := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 := by omega
      have hrest : ∀ c : Ctr, decGo false c = (c, false) := by
        intro c
        induction c with
        | nil => rfl
        | cons y c ihc => obtain ⟨b', a'⟩ := y; simp [decGo, ihc]
      simp only [ctrOf, decGo, hb, Bool.not_true, Bool.and_false, if_true, e1, e2, hrest]

/-- **The decrement passes**: before pass `i < v` the leg is in mode `D` on
the word of value `v - i`, and pass `i` emits `contD` (`v - i - 1 ≠ 0`) or
`contT` (`= 0`), writing the word of value `v - i - 1`. -/
theorem leg_run (S : Stage) (v : ℕ) (hS : StageOK S v) :
    ∀ i, i ≤ v → legState S v i = (modeAt v i, S.word (v - i))
  | 0, _ => rfl
  | i + 1, h => by
    have ih := leg_run S v hS i (by omega)
    have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
      (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)])
      hS.tail
    rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
      anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
    have hmi : modeAt v i = .D := by simp [modeAt]; omega
    simp only [legState, ih, hmi]
    rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
      from rfl, hpass]
    simp only [finKey, Option.getD_some]
    refine Prod.ext ?_ ?_
    · by_cases h0 : v - i - 1 = 0
      · have : ¬ i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
      · have : i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
    · show trvWord _ _ _ _ _ _ = trvWord _ _ _ _ _ _
      rw [show v - i - 1 = v - (i + 1) by omega]

/-- **Keys of the decrement passes**: pass `i < v` emits `cont`, `contT`
exactly on the pass whose result is zero. -/
theorem leg_keys_cont (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ) (hi : i < v) :
    legKey S v i = some (if v - i - 1 ≠ 0 then .contD else .contT) := by
  rw [legKey, leg_run S v hS i hi.le]
  have hmi : modeAt v i = .D := by simp [modeAt, hi]
  have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
    (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)]) hS.tail
  rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
    anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
  simp only [hmi]
  rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
    from rfl, hpass]
  by_cases h0 : v - i - 1 = 0 <;> simp [finKey, h0]

/-- The zero counter of width `w`. -/
theorem anyW_ctrOf_zero (pb : List Bool) : anyW (ctrOf pb 0) = false := by
  induction pb with
  | nil => rfl
  | cons b pb ih => simp [ctrOf, anyW, ih]

/-- **The exit pass, next stage**: pass `v` emits `exitKey k (c' ≠ 0)` for
the stage's program key `k` and the next counter `c'`, and stars `c'`. -/
theorem leg_key_exit_move (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK) (c' : Ctr)
    (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    legKey S v v = some (exitKey k (anyW c')) ∧
      (runQ (.d (legState S v v).1 false) (legState S v v).2).1 =
        trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl, hpost,
    term_pass_move _ _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  exact ⟨rfl, rfl⟩

theorem tRun_append (s : State) (l₁ l₂ : List Bool) :
    tRun s (l₁ ++ l₂) = ((tRun s l₁).1 ++ (tRun (tRun s l₁).2 l₂).1,
        (tRun (tRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tRun, ih]

theorem stepQ_bad (s : Sym) : stepQ .bad s = (s, .bad) := rfl

theorem runQ_bad (l : List Sym) : (runQ .bad l).2 = .bad := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [runQ, stepQ_bad] using ih

/-- Under the codebook, the table simulates every non-failing structural run. -/
theorem tRun_sim (φ : Q → State)
    (hφ : ∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) :
    ∀ (l : List Sym) (q : Q), Reach q → (runQ q l).2 ≠ .bad →
      tRun (φ q) (symBits l) = (symBits (runQ q l).1, φ (runQ q l).2)
  | [], _, _, _ => rfl
  | s :: l, q, hq, hne => by
    have hs : (stepQ q s).2 ≠ .bad := by
      intro hb
      apply hne
      rw [runQ_cons]
      simp only
      rw [hb]
      exact runQ_bad l
    have ih := tRun_sim φ hφ l (stepQ q s).2 (Reach.next s hq hs)
      (by rw [runQ_cons] at hne; exact hne)
    simp only [symBits, List.flatMap_cons] at ih ⊢
    rw [tRun_append, hφ q s hq hs, ih, runQ_cons]
    rfl

/-- **One pass in the table**: under the codebook, if the structural pass in
mode `μ` on the word `l` ends with key `k`, the table started at the header
state `initial μ` on `1 · bits l` outputs `1 · bits` of the structural output
and ends at a final state of live key `k`. -/
theorem table_pass (hC : TrvCodebook) (μ : Mode) (l : List Sym) (k : Key)
    (hk : (runQ (.d μ false) l).2 = .fin k) :
    (tRun (initial μ) (true :: symBits l)).1 = true :: symBits (runQ (.d μ false) l).1 ∧
      finalKey (tRun (initial μ) (true :: symBits l)).2 = some (.live k) := by
  obtain ⟨φ, h0, h1, h2⟩ := hC
  have hsim := tRun_sim φ h1 l (.d μ false) (Reach.start μ) (by rw [hk]; simp)
  have e : tRun (initial μ) (true :: symBits l) =
      (true :: symBits (runQ (.d μ false) l).1, φ (.fin k)) := by
    simp only [tRun, (h0 μ).1, (h0 μ).2, hsim, hk]
  rw [e]
  exact ⟨rfl, h2 k⟩

/-- **The whole leg in the table** (modulo `TrvCodebook`): for a stage with
counter value `v`, the table's final key of pass `i < v` is `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass reaching zero),
and every pass writes the next pass's word. -/
theorem leg_keys_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ)
    (hi : i < v) :
    tableKey S v i = some (.live (if v - i - 1 ≠ 0 then .contD else .contT)) ∧
      (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).1 =
        true :: symBits (legState S v (i + 1)).2 := by
  have hk := leg_keys_cont S v hS i hi
  unfold legKey at hk
  have hfin : (runQ (.d (legState S v i).1 false) (legState S v i).2).2 =
      .fin (if v - i - 1 ≠ 0 then .contD else .contT) := by
    revert hk
    cases (runQ (.d (legState S v i).1 false) (legState S v i).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, h1⟩

/-- **The exit pass in the table, next stage** (modulo `TrvCodebook`): the
key is `exitKey k (c' ≠ 0)` and the output word stars the next counter. -/
theorem leg_exit_move_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v)
    (k : PK) (c' : Ctr) (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    tableKey S v v = some (.live (exitKey k (anyW c'))) ∧
      (tRun (initial (legState S v v).1) (true :: symBits (legState S v v).2)).1 =
        true :: symBits (trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl) := by
  obtain ⟨h, hw⟩ := leg_key_exit_move S v hS k c' post' hpost hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k (anyW c')) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, by rw [h1, hw]⟩

end Tile.Construction.Travel.RouteOK



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

/-- The eight fixed reader roles satisfy the station boundary clauses. -/
theorem reader_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ readerPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (p : Parity) (next : Tile.Construction.Passes.Fan.Core.State)
    (q : PhysicalMove 3 Label) (hq : q ∈ guidePiece p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

theorem excursionPoint_x_bounds :
    ∀ (w : Output) (i : Fin (excursionPoints w).length),
      2 ≤ (excursionPoint w i).1 ∧ (excursionPoint w i).1 ≤ 4 := by
  decide

theorem excursion_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ excursionPiece p s b) :
    2 ≤ q.1 0 ∧ q.1 0 ≤ 4 := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact excursionPoint_x_bounds (output s b) i

theorem rawStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (output s b).1 := by
    cases (output s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

theorem nativeReturnPath_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPath p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (output s b).1 i
  by_cases hc : crossesDown p (output s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPiece p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a
      simp [pos]

theorem nativeStation_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStationPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hpre' | hexcursion
    · rcases List.mem_append.mp hpre' with hreader | hstore
      · exact reader_geometry p s b q hreader
      · have hx := nativeStore_x_bounds p s b q hstore
        refine ⟨hx.1, by omega, ?_, ?_⟩
        · intro hlow
          exact nativeStore_low_face p s b q hstore hlow
        · intro hhigh
          omega
    · have hx := excursion_x_bounds p s b q hexcursion
      refine ⟨by omega, by omega, by omega, by omega⟩
  · have hx := nativeReturn_x_bounds p s b q hreturn
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem template_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ (fanDriver p).template s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry p s b q hnative
    · exact guide_geometry p (nextState s b) q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



end

-- source: Tile.Construction.Transport.RenderFields
section

set_option autoImplicit false

namespace Tile.Construction.Transport.RenderFields

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem RenderedEq.symm {c c' : Content} (h : RenderedEq c c') : RenderedEq c' c := by
  obtain ⟨hn, hd, hcb, hp, ht⟩ := h
  exact ⟨hn.symm, hd.symm, hcb.symm, hp.symm, fun r s h1 h2 => (ht r s h1 (hn ▸ h2)).symm⟩

@[simp] theorem toks_nil : toks [] = [] := rfl

theorem toks_cons (x : Sym) (l : List Sym) : toks (x :: l) = symToks x ++ toks l := by
  simp [toks]

theorem toks_append (l l' : List Sym) : toks (l ++ l') = toks l ++ toks l' := by
  simp [toks, List.flatMap_append]

theorem decode_encF (x : Sym) (l : List Bool) : decode (encF x ++ l) = symToks x ++ decode l := by
  cases x with
  | D x => rfl
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | SEG v => rfl
  | flag m em t => cases m <;> rfl
  | P x => rfl
  | E => rfl

theorem decode_bits : ∀ l : List Sym, decode (bits l) = toks l
  | [] => rfl
  | x :: l => by rw [bits_cons, decode_encF, decode_bits l, toks_cons]

/-- Equal bit rows have equal chunk lists. -/
theorem toks_eq_of_bits {l l' : List Sym} (h : bits l = bits l') : toks l = toks l' := by
  rw [← decode_bits l, h, decode_bits]

theorem shape_eq_of_toks {l l' : List Sym} (h : toks l = toks l') : shape l = shape l' := by
  simp only [shape, h]

@[simp] theorem shape_nil : shape [] = [] := rfl

theorem shape_cons (x : Sym) (l : List Sym) :
    shape (x :: l) = (symToks x).map erase ++ shape l := by
  simp [shape, toks_cons]

theorem shape_append (l l' : List Sym) : shape (l ++ l') = shape l ++ shape l' := by
  simp [shape, toks_append]

theorem length_toks (l : List Sym) : (toks l).length = (shape l).length := by
  simp [shape]

theorem shape_cnts : ∀ k : List (Bool × Bool),
    shape (k.map fun x => Sym.cnt x.1 x.2) = pairToks k
  | [] => rfl
  | p :: k => by
      rw [List.map_cons, shape_cons, shape_cnts k]
      rfl

theorem shape_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    shape (cbSyms ss i cb) = cbShape cb
  | _, [] => rfl
  | i, k :: ks => by
      rw [cbSyms, shape_cons, shape_append, shape_cnts, shape_cbSyms ss (i + 1) ks]
      rfl

theorem shape_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    shape (flagSyms L em t i ms) = flagShape ms
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, shape_cons, shape_flagSyms L em t (i + 1) ms]
      rfl

theorem shape_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : shape (segSyms c live em t r s) = segShape (c.tab r s) := by
  rw [segSyms, shape_cons, shape_flagSyms]
  rfl

theorem shape_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    shape (recSyms c mk r) = recShape c r := by
  rw [recSyms, shape_cons, segsOf, shape_append, shape_append, shape_append, shape_segSyms,
    shape_segSyms, shape_segSyms, shape_segSyms]
  simp [recShape, symToks, erase]

theorem shape_recsFrom (c : Content) (mk : Marks) : ∀ r k : ℕ,
    shape (recsFrom c mk r k) = recsShape c r k
  | _, 0 => rfl
  | r, k + 1 => by
      rw [recsFrom, shape_append, shape_recSyms, shape_recsFrom c mk (r + 1) k]
      rfl

theorem shape_preSyms (c : Content) (mk : Marks) :
    shape (preSyms c mk) = .D c.dig.1 :: .D c.dig.2 :: (cbShape c.cb ++ [.S false]) := by
  rw [preSyms, shape_append, shape_append, shape_cbSyms]
  rfl

theorem shape_postSyms (c : Content) :
    shape (postSyms c) = .S false :: (c.probe.map Tok.bit ++ [.S false, .E]) := by
  have hp : ∀ l : List Bool, shape (l.map Sym.P) = l.map Tok.bit := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, shape_cons, ih]; rfl
  rw [postSyms, shape_cons, shape_append, hp]
  rfl

/-- **The shape of a render depends on the content only.** -/
theorem shape_render (c : Content) (mk : Marks) : shape (render c mk) = renderShape c := by
  rw [render, shape_append, shape_append, shape_preSyms, shape_cons, shape_recsFrom,
    shape_postSyms]
  simp [renderShape, symToks, erase]

/-- Cancel a run of tokens drawn from one injective family, followed on both sides by a token
outside the family. -/
theorem map_append_cancel {α : Type} (f : α → Tok) (hf : Function.Injective f) (P : Tok → Prop)
    (hP : ∀ a, P (f a)) :
    ∀ (l l' : List α) (Y Y' : List Tok), (∀ t, Y.head? = some t → ¬ P t) →
      (∀ t, Y'.head? = some t → ¬ P t) → l.map f ++ Y = l'.map f ++ Y' → l = l' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: l', Y, _, hY, _, h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY (f a) (by simp [h]))
  | a :: l, [], _, Y', _, hY', h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY' (f a) (by simp [← h]))
  | a :: l, b :: l', Y, Y', hY, hY', h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hYY⟩ := map_append_cancel f hf P hP l l' Y Y' hY hY' h
      exact ⟨by rw [hf hab, hl], hYY⟩

theorem pairToks_cancel : ∀ (k k' : List (Bool × Bool)) (Y Y' : List Tok),
    (∀ t, Y.head? = some t → ¬ IsBit t) → (∀ t, Y'.head? = some t → ¬ IsBit t) →
      pairToks k ++ Y = pairToks k' ++ Y' → k = k' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [pairToks] using h⟩
  | [], p :: k', Y, _, hY, _, h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY (Tok.bit p.1) (by simp [h])) trivial).elim
  | p :: k, [], _, Y', _, hY', h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY' (Tok.bit p.1) (by simp [← h])) trivial).elim
  | p :: k, q :: k', Y, Y', hY, hY', h => by
      simp only [pairToks, List.cons_append, List.cons.injEq, Tok.bit.injEq] at h
      obtain ⟨h1, h2, h⟩ := h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' Y Y' hY hY' h
      exact ⟨by rw [Prod.ext h1 h2, hk], hYY⟩

theorem head_S_notBit (st : Bool) (Y : List Tok) :
    ∀ t, (Tok.S st :: Y).head? = some t → ¬ IsBit t := by
  intro t ht
  simp only [List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

/-- `CB` followed by an `S` starts with an `S`. -/
theorem cbShape_append_S (cb : List (List (Bool × Bool))) (Z : List Tok) :
    ∃ Y, cbShape cb ++ (.S false :: Z) = .S false :: Y := by
  cases cb with
  | nil => exact ⟨Z, rfl⟩
  | cons k ks => exact ⟨pairToks k ++ cbShape ks ++ .S false :: Z, by simp [cbShape]⟩

theorem cbShape_cancel : ∀ (cb cb' : List (List (Bool × Bool))) (X X' : List Tok),
    cbShape cb ++ (.S false :: .B false false :: X) = cbShape cb' ++
        (.S false :: .B false false :: X') →
      cb = cb' ∧ X = X'
  | [], [], _, _, h => ⟨rfl, by simpa [cbShape] using h⟩
  | [], k :: ks, X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X')
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, [], X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, k' :: ks', X, X', h => by
      simp only [cbShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
          List.append_assoc] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      obtain ⟨Y', hY'⟩ := cbShape_append_S ks' (.B false false :: X')
      rw [hY, hY'] at h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' _ _ (head_S_notBit _ _) (head_S_notBit _ _) h
      rw [← hY, ← hY'] at hYY
      obtain ⟨hks, hX⟩ := cbShape_cancel ks ks' X X' hYY
      exact ⟨by rw [hk, hks], hX⟩

/-- Records followed by an `S` start with a `B` or an `S`, never a flag. -/
theorem recsShape_head (c : Content) (r k : ℕ) (Y : List Tok) :
    ∀ t, (recsShape c r k ++ (.S false :: Y)).head? = some t → ¬ IsF t := by
  intro t ht
  cases k with
  | zero =>
      simp only [recsShape, List.nil_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id
  | succ k =>
      simp only [recsShape, recShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id

theorem flagShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : flagShape ms ++ Y = flagShape ms' ++ Y') : ms = ms' ∧ Y = Y' :=
  map_append_cancel (fun m => Tok.F m false false)
    (fun a b hab => by simpa using hab) IsF (fun _ => trivial) ms ms' Y Y' hY hY' h

theorem segShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : segShape ms ++ Y = segShape ms' ++ Y') : ms = ms' ∧ Y = Y' := by
  simp only [segShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and] at h
  exact flagShape_cancel ms ms' Y Y' hY hY' h

theorem segShape_head (ms : List Mark) (Y : List Tok) :
    ∀ t, (segShape ms ++ Y).head? = some t → ¬ IsF t := by
  intro t ht
  simp only [segShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

theorem recsShape_cancel {c c' : Content} : ∀ (r k k' : ℕ) (Y Y' : List Tok),
    recsShape c r k ++ (.S false :: Y) = recsShape c' r k' ++ (.S false :: Y') →
      k = k' ∧ (∀ i s, r ≤ i → i < r + k → c.tab i s = c'.tab i s) ∧ Y = Y'
  | _, 0, 0, _, _, h => ⟨rfl, fun _ _ h1 h2 => by omega, by simpa [recsShape] using h⟩
  | _, 0, k' + 1, _, _, h => by simp [recsShape, recShape] at h
  | _, k + 1, 0, _, _, h => by simp [recsShape, recShape] at h
  | r, k + 1, k' + 1, Y, Y', h => by
      simp only [recsShape, recShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
        List.append_assoc] at h
      obtain ⟨h0, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h1, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h2, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h3, h⟩ := segShape_cancel _ _ _ _ (recsShape_head _ _ _ _)
        (recsShape_head _ _ _ _) h
      obtain ⟨hk, ht, hY⟩ := recsShape_cancel (r + 1) k k' Y Y' h
      refine ⟨by rw [hk], fun i s hi1 hi2 => ?_, hY⟩
      rcases Nat.lt_or_ge r i with hri | hri
      · exact ht i s (by omega) (by omega)
      · obtain rfl : i = r := by omega
        fin_cases s
        · exact h0
        · exact h1
        · exact h2
        · exact h3

/-- **RenderFields** (`docs/r5-transport-proof.md` §1.7): the bit row of a render determines the
rendered fields of its content, in particular the record count. -/
theorem render_fields_injective (c c' : Content) (mk mk' : Marks)
    (h : bits (render c mk) = bits (render c' mk')) : RenderedEq c c' := by
  have hs := shape_eq_of_toks (toks_eq_of_bits h)
  rw [shape_render, shape_render] at hs
  simp only [renderShape, List.cons.injEq, Tok.D.injEq] at hs
  obtain ⟨hd1, hd2, hs⟩ := hs
  obtain ⟨hcb, hs⟩ := cbShape_cancel _ _ _ _ hs
  obtain ⟨hn, ht, hs⟩ := recsShape_cancel 1 c.n c'.n _ _ hs
  obtain ⟨hp, -⟩ := map_append_cancel Tok.bit (fun a b hab => by simpa using hab) IsBit
    (fun _ => trivial) c.probe c'.probe _ _ (head_S_notBit _ _) (head_S_notBit _ _) hs
  exact ⟨hn, Prod.ext hd1 hd2, hcb, hp, fun r s h1 h2 => ht r s h1 (by omega)⟩

/-- Split a token equation at pieces of equal shape. -/
theorem toks_split {A B A' B' : List Sym} (h : toks (A ++ B) = toks (A' ++ B'))
    (hs : shape A = shape A') : toks A = toks A' ∧ toks B = toks B' := by
  rw [toks_append, toks_append] at h
  exact List.append_inj h (by rw [length_toks, length_toks, hs])

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (r a b : ℕ),
    recsFrom c mk r (a + b) = recsFrom c mk r a ++ recsFrom c mk (r + a) b
  | r, 0, b => by simp [recsFrom]
  | r, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega, recsFrom_succ, recsFrom_succ,
        recsFrom_add c mk (r + 1) a b, List.append_assoc, show r + 1 + a = r + (a + 1) by omega]

/-- Equal chunk lists of one record under two mark sets give equal chunk lists of each segment. -/
theorem segToks_of_recToks (c : Content) (mk mk' : Marks) (r : ℕ)
    (h : toks (recSyms c mk r) = toks (recSyms c mk' r)) (s : Fin 4) :
    toks (segSyms c mk.live mk.em mk.t r s) = toks (segSyms c mk'.live mk'.em mk'.t r s) := by
  simp only [recSyms, segsOf, toks_cons, List.append_assoc] at h
  have h := (List.append_inj h rfl).2
  have e : ∀ s : Fin 4, shape (segSyms c mk.live mk.em mk.t r s) =
      shape (segSyms c mk'.live mk'.em mk'.t r s) := fun s => by
    rw [shape_segSyms, shape_segSyms]
  obtain ⟨h0, h⟩ := toks_split h (e 0)
  obtain ⟨h1, h⟩ := toks_split h (e 1)
  obtain ⟨h2, h3⟩ := toks_split h (e 2)
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- In the LIVE segment, a T mark at ordinal `j` is seen at the same ordinal under the other
marks. -/
theorem flag_t_of_toks {em em' t' : Option ℕ} {L' : Bool} {j : ℕ} :
    ∀ (i : ℕ) (ms : List Mark),
      toks (flagSyms true em (some j) i ms) = toks (flagSyms L' em' t' i ms) →
        i ≤ j → j < i + ms.length → L' = true ∧ t' = some j
  | _, [], _, h1, h2 => by simp at h2; omega
  | i, m :: ms, h, h1, h2 => by
      rw [flagSyms, flagSyms, toks_cons, toks_cons] at h
      obtain ⟨hh, h⟩ := List.append_inj h rfl
      simp only [symToks] at hh
      injection hh with hh _
      injection hh with _ _ ht
      rcases Nat.lt_or_ge i j with hij | hij
      · exact flag_t_of_toks (i + 1) ms h (by omega) (by simp at h2; omega)
      · obtain rfl : i = j := by omega
        have e : (L' && decide (t' = some i)) = true := by simpa using ht.symm
        simpa using e

/-- **RenderMarks, general marks.** If `mk` has LIVE at a real record `lv` and T at an ordinal
of that segment, any `mk'` with the same bit row of the same content has the same LIVE and T. -/
theorem live_t_of_bits {c : Content} {mk mk' : Marks} {lv : ℕ × Fin 4} {j : ℕ}
    (h : bits (render c mk) = bits (render c mk')) (hl : mk.live = some lv) (ht : mk.t = some j)
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    mk'.live = some lv ∧ mk'.t = some j := by
  have h := toks_eq_of_bits h
  have hsplit : ∀ m : Marks, render c m = (preSyms c m ++ (Sym.B (decide (m.bstar = some 0))
      (decide (m.bdag = some 0)) :: recsFrom c m 1 (lv.1 - 1))) ++
      (recSyms c m lv.1 ++ (recsFrom c m (lv.1 + 1) (c.n - lv.1) ++ postSyms c)) := by
    intro m
    have e : recsFrom c m 1 c.n = recsFrom c m 1 (lv.1 - 1) ++
        (recSyms c m lv.1 ++ recsFrom c m (lv.1 + 1) (c.n - lv.1)) := by
      have := recsFrom_add c m 1 (lv.1 - 1) ((c.n - lv.1) + 1)
      rw [show lv.1 - 1 + ((c.n - lv.1) + 1) = c.n by omega,
        show 1 + (lv.1 - 1) = lv.1 by omega, recsFrom_succ] at this
      exact this
    rw [render, e]
    simp only [List.append_assoc, List.cons_append]
  rw [hsplit, hsplit] at h
  have hA : shape (preSyms c mk ++ (Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) :: recsFrom c mk 1 (lv.1 - 1))) =
      shape (preSyms c mk' ++ (Sym.B (decide (mk'.bstar = some 0))
      (decide (mk'.bdag = some 0)) :: recsFrom c mk' 1 (lv.1 - 1))) := by
    rw [shape_append, shape_append, shape_preSyms, shape_preSyms, shape_cons, shape_cons,
      shape_recsFrom, shape_recsFrom]
    rfl
  obtain ⟨-, h⟩ := toks_split h hA
  obtain ⟨h, -⟩ := toks_split h (by rw [shape_recSyms, shape_recSyms])
  have hseg := segToks_of_recToks c mk mk' lv.1 h lv.2
  rw [segSyms, segSyms, toks_cons, toks_cons] at hseg
  obtain ⟨hh, hseg⟩ := List.append_inj hseg rfl
  simp only [symToks] at hh
  injection hh with hh _
  injection hh with hlv
  have e1 : decide (mk.live = some (lv.1, lv.2)) = true := by simp [hl]
  have hlv' : mk'.live = some lv := by
    rw [hlv] at e1
    simpa using e1
  refine ⟨hlv', ?_⟩
  rw [ht, decide_eq_true (by simp [hl] : mk.live = some (lv.1, lv.2))] at hseg
  exact (flag_t_of_toks 0 _ hseg (Nat.zero_le _) (by omega)).2

/-- **RenderMarks** (`docs/r5-transport-proof.md` §1.7): equal bit rows of two `stage … 0`
renders, with the first side's LIVE record and T ordinal in range, have the same LIVE position and
T ordinal. -/
theorem render_stage_marks {c c' : Content} {lv lv' : ℕ × Fin 4} {j j' : ℕ}
    (h : bits (render c (stage lv j c.n 0)) = bits (render c' (stage lv' j' c'.n 0)))
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    lv = lv' ∧ j = j' := by
  have hc := render_fields_injective _ _ _ _ h
  rw [← render_congr hc] at h
  have hst : ∀ (l : ℕ × Fin 4) (i m : ℕ), stage l i m 0 =
      ⟨none, some 0, none, some l, some 0, some i⟩ := by
    intro l i m
    simp [stage, cursorMarks]
  obtain ⟨hl, ht⟩ := live_t_of_bits h (by rw [hst]) (by rw [hst]) h1 h2 h3
  rw [hst] at hl ht
  exact ⟨(Option.some.inj hl).symm, (Option.some.inj ht).symm⟩

end Tile.Construction.Transport.RenderFields



end

-- source: Tile.Construction.Chain.Footprint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

end Legs

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

end Tile.Construction.Chain.Footprint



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

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Chain.DelayBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.Stage

open Tile.Construction.Passes.Delay.Word (passKey)

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

end Pieces

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `Tile.Construction.Chain.Footprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (lastPass w : ℤ) = Tile.Construction.Chain.Footprint.dlyLast n := by
  have h1 : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    have := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
    unfold Tile.Construction.Chain.RetentionHome.Lz at this
    omega
  rw [lastPass_eq, hn, Tile.Construction.Chain.Footprint.dlyLast,
      Tile.Construction.Chain.RetentionHome.Lz]
  omega

end Rounds

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Sched

end Tile.Construction.Chain.DelayBox



end

-- source: Tile.Construction.Passes.Fan.SegmentSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentSeparation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem polyline_x_bounds (xs : List Pt) (lo hi : Int)
    (hcorner : ∀ q ∈ xs, lo ≤ q.1 ∧ q.1 ≤ hi) :
    ∀ q ∈ polyline xs, lo ≤ q.1 ∧ q.1 ≤ hi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      simpa [polyline] using hcorner q (by simpa [polyline] using hq)
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hcorner q (by simp)
      · have ha := hcorner a (by simp)
        have hb := hcorner b (by simp)
        have hx := axisSegment_x_between a b q hs
        omega
      · exact ih (fun r hr => hcorner r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem lowerPoints_x_bounds (first : Bool) (x : Int)
    (q : Pt) (hq : q ∈ lowerPoints first x) :
    x-1 ≤ q.1 ∧ q.1 ≤ x + (if first then 1 else 0) := by
  have hc : ∀ r ∈ lowerCorners first x,
      x-1 ≤ r.1 ∧ r.1 ≤ x + (if first then 1 else 0) := by
    cases first <;> simp [lowerCorners] <;> omega
  exact polyline_x_bounds (lowerCorners first x)
    (x-1) (x + (if first then 1 else 0)) hc q hq

theorem lowerPiece_x_bounds (p : Parity) (first : Bool) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ lowerPiece p first x) :
    x-1 ≤ a.1 0 ∧ a.1 0 ≤ x + (if first then 1 else 0) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hq := lowerPoints_x_bounds first x (point (lowerPoints first x) i)
    (List.getElem_mem i.isLt)
  simpa [serialPiece,pos] using hq

theorem westPiece_x_bounds (p : Parity) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ westRoutePiece p x) :
    x-31 ≤ a.1 0 ∧ a.1 0 ≤ x-2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hii : i.val < 30 := i.isLt
  simp [pos]
  omega

theorem segment_x_bounds (p : Parity) (first : Bool) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p first j) :
    routeColumn j-32 ≤ a.1 0 ∧
      a.1 0 ≤ routeColumn j + (if first then 1 else 0) := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · have h := lowerPiece_x_bounds p first (routeColumn j) a hlower
      omega
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      omega
  · simp only [List.mem_singleton] at hfork
    subst a
    cases first <;> simp [pos] <;> omega

end Tile.Construction.Passes.Fan.SegmentSeparation



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Chain.Word
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Word

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Chain.MarkedCounter.V2

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Select.Select (encF enc)

theorem recsFrom_cb (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) :
    ∀ (k r : ℕ), recsFrom { c with cb := x } mk r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_cb c mk x k (r + 1)]; rfl

section Codec

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord seedContent seedMarks)

open Tile.Construction.Model.WordCodec (tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

end Codec

end Tile.Construction.Chain.Word



end

-- source: Tile.Construction.Passes.Out.WindowGate
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.WindowGate

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates (GenKind chainRoles kinds0 kinds1 kinds3 kindCells)

/-- `place` is injective in the turned point. -/
theorem place_inj {n : ℕ} {b : Position 3} {s s' : ℕ} {v w : Pt}
    (h : place n b s v = place n b s' w) : rot v s = rot w s' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [place] at h0 h1 h2
  generalize rot v s = p at h0 h1 h2 ⊢
  generalize rot w s' = q at h0 h1 h2 ⊢
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp [vec] at h0 h1 h2
  simp only [Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

end Tile.Construction.Passes.Out.WindowGate



end

-- source: Tile.Construction.Intake.DispEnvTail
section

set_option autoImplicit false

set_option linter.unusedVariables false

namespace Tile.Construction.Intake.DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fan.StructuralGuide (axisSegment polyline)

section Literal

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

section FanPos

open Tile.Checker.TreeStock (pos)

/-- The position of every element of a mapped list. -/
theorem map_fst_map {α β : Type} (l : List α) (f : α → Position 3 × β) :
    (l.map f).map Prod.fst = l.map (fun a => (f a).1) := by
  rw [List.map_map]
  rfl

/-- Positions of a `flatMap` whose blocks' positions depend only on the position. -/
theorem map_fst_flatMap {α β : Type} (g : Position 3 × α → List (Position 3 × β))
    (h : Position 3 → List (Position 3)) (hg : ∀ x, (g x).map Prod.fst = h x.1) :
    ∀ l : List (Position 3 × α), (l.flatMap g).map Prod.fst = (l.map Prod.fst).flatMap h
  | [] => rfl
  | x :: l => by
      simp only [List.flatMap_cons, List.map_append, List.map_cons, hg x,
        map_fst_flatMap g h hg l]

/-- Positions of a `flatMap` over any list. -/
theorem map_flatMap_any {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap_any f g l]

theorem all_map_any {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).all q = l.all (fun a => q (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.all_cons, all_map_any f q l]

theorem reader_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralReader.readerPiece p s b).map Prod.fst =
        readerPosL b := by
  unfold Tile.Construction.Passes.Fan.StructuralReader.readerPiece readerPosL
  rw [map_fst_map]

theorem rawStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst =
      rawStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece rawStorePos
  cases p
  · simp only [List.map_append, map_fst_map]
    rfl
  · simp only [List.map_append, map_fst_map]
    rfl

theorem nativeStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst =
      nativeStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece nativeStorePos
  dsimp only
  rw [map_fst_flatMap _ _ ?_, rawStore_fst]
  rintro ⟨q, t⟩
  dsimp only
  split_ifs <;> rfl

theorem excursion_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b).map Prod.fst =
      excursionPos (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece excursionPos
  rw [map_fst_map]

theorem nativeReturn_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPos p (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeReturnPiece
      Tile.Construction.Passes.Fan.Station.nativeReturnPath
    nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    -- `split_ifs` also splits the bridge's `if p then 5 else 3` on the right only (the left
    -- keeps it inside `returnBridge`), so fix `p` and close the inconsistent branches.
    split_ifs <;> cases p <;> first | rfl | contradiction | simp_all
  · cases p <;> rfl

theorem guide_fst (p : Bool) (next : Tile.Construction.Passes.Fan.Core.State) :
    (Tile.Construction.Passes.Fan.StructuralGuide.guidePiece p next).map Prod.fst = guidePos := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.guidePiece guidePos
  rw [map_fst_map]

/-- **The station template's positions are `stationPos`**, for every control state. -/
theorem station_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst =
      stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece stationPos
  simp only [List.map_append, reader_fst, nativeStore_fst, excursion_fst, nativeReturn_fst,
    guide_fst, List.map_cons, List.map_nil]
  all_goals rfl

theorem ofPos_pos (a b c : ℤ) : ofPos (pos a b c) = (a, b, c) := rfl

theorem rawStorePos_eq (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    rawStorePos p b o = startP p b ++ runP p b o.1 ++ termP p o.1 := by
  cases p <;> rfl

theorem cover_rawStore (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((rawStorePos p b o).map ofPos) (rawStoreB p b o.1) := by
  rw [rawStorePos_eq, List.map_append, List.map_append]
  refine ((Shear.covers_points _).append ?_).append (Shear.covers_points _)
  unfold runP
  simp only [List.map_map, Function.comp_def, ofPos_pos]
  exact Shear.covers_upF (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
    (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)

theorem nativeStore_cells (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeStorePos p b o).map ofPos =
      (rawStorePos p b o).flatMap fun q =>
        preS p o.1 q ++ Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (ofPos q) :: [] := by
  unfold nativeStorePos
  try dsimp only
  rw [map_flatMap_any]
  congr 1
  funext q
  try dsimp only
  unfold preS
  split_ifs <;> first | rfl | contradiction

theorem cover_store (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeStorePos p b o).map ofPos)
      ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
          (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
              Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) := by
  rw [nativeStore_cells]
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1) ofPos
      (preS p o.1) (fun _ => [])
    _ (cover_rawStore p b o) ?_
  intro q _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
  · simp at hd

/-- The excursion lies in the segment boxes of its corners. -/
theorem cover_excursion (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((excursionPos o).map ofPos)
      (Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
          o)) := by
  intro q hq
  unfold excursionPos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h :
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i ∈
          Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o := by
    unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint
    exact List.getElem_mem ..
  obtain ⟨bx, hbx, hin⟩ :=
    Tile.Construction.Passes.Lift.PolylineShear.covers_polyline
        (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) _ h
  exact ⟨bx, hbx, hin⟩

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    polyline guideCorners := rfl

/-- The guide lies in the segment boxes of its corners. -/
theorem cover_guide : Segments.Covers (guidePos.map ofPos) (Segments.pieceBoxes guideCorners) := by
  intro q hq
  unfold guidePos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
      Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
    unfold Tile.Construction.Passes.Fan.StructuralGuide.thisPoint
        Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
    exact List.getElem_mem ..
  rw [guidePoints_eq] at h
  obtain ⟨bx, hbx, hin⟩ := Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners
      _ h
  exact ⟨bx, hbx, hin⟩

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w =
      ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0), (3, 17, 0),
          (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w =
      ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
          (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints
  simp only [Shear.map_bind_cast]

theorem cover_return (p w : Bool) :
    Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
        (rawReturnB p w) := by
  cases p
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w) _
    rw [even_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 3 17 3 17)).append
      (Shear.covers_points _)
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w) _
    rw [odd_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 5 18 3 18)).append
      (Shear.covers_points _)

theorem finRange_returnPoint (p w : Bool) :
    (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).map
      (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w) =
          Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w := by
  first
    | exact List.finRange_map_get (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [Tile.Construction.Passes.Fan.StructuralReturn.returnPoint])

theorem nativeReturn_cells (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeReturnPos p o).map ofPos =
      (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
          o.1).length).flatMap (fun i =>
        ([] : List (ℤ × ℤ × ℤ)) ++
          Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1 i) :: postR p o.1 i) ++
                loC p := by
  unfold nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    try dsimp only
    unfold postR
    cases Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i <;> rfl
  · cases p <;> rfl

theorem cover_nativeReturn (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeReturnPos p o).map ofPos)
      (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
          (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1,
              3))]) ++ pts (loC p)) := by
  rw [nativeReturn_cells]
  refine Segments.Covers.append ?_ (Shear.covers_points _)
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
    (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1) (fun _ => []) (postR p o.1) _
        ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p o.1
  · intro i _ d hd
    simp only [List.nil_append, postR] at hd
    -- case on the crossing only: `split_ifs` would also split the bridge column `if p`
    by_cases hc : Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i = true
    · rw [if_pos hc, List.mem_singleton] at hd
      rw [hd]
      exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
    · rw [if_neg hc] at hd
      simp at hd

/-- **The station cells lie in the station boxes.** -/
theorem cover_station (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((stationPos p b o).map ofPos) (stBoxes p b o) := by
  unfold stationPos stBoxes
  simp only [List.map_append]
  exact (((((Shear.covers_points _).append (cover_store p b o)).append (cover_excursion o)).append
    (cover_nativeReturn p o)).append cover_guide).append (Shear.covers_points _)

theorem posOK_of_box {bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} {x : Position 3} (h : fanBox bx = true)
    (hc : Segments.InBox bx.1 bx.2 (ofPos x)) : posOK x = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  unfold Segments.InBox at hc
  simp only [ofPos] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  unfold posOK
  refine decide_eq_true ⟨⟨by omega, by omega, by omega, by omega⟩, fun hx hz => ?_⟩
  rcases h5 (by omega) (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; omega
  · right; omega

/-- Every box of a concatenation. -/
theorem ball_append {L M : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))}
    (hL : ∀ bx ∈ L, fanBox bx = true) (hM : ∀ bx ∈ M, fanBox bx = true) :
    ∀ bx ∈ L ++ M, fanBox bx = true :=
  fun bx hbx => (List.mem_append.mp hbx).elim (hL bx) (hM bx)

theorem reader_boxes (b : Bool) : ∀ bx ∈ pts ((readerPosL b).map ofPos), fanBox bx = true := by
  cases b <;> decide +kernel

theorem store_boxes (p b w : Bool) :
    ∀ bx ∈
        (rawStoreB p b w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2))],
      fanBox bx = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem excursion_boxes (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
        o), fanBox bx = true := by
  obtain ⟨a, c, d⟩ := o
  cases a <;> cases c <;> cases d <;> decide +kernel

theorem return_boxes (p w : Bool) :
    ∀ bx ∈
        ((rawReturnB p w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3))]) ++
            pts (loC p),
      fanBox bx = true := by
  cases p <;> cases w <;> decide +kernel

theorem guide_boxes : ∀ bx ∈ Segments.pieceBoxes guideCorners, fanBox bx = true := by
  decide +kernel

theorem fork_boxes : ∀ bx ∈ pts ([pos 31 1 0].map ofPos), fanBox bx = true := by
  decide +kernel

theorem stBoxes_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ stBoxes p b o, fanBox bx = true := by
  unfold stBoxes
  exact ball_append (ball_append (ball_append (ball_append (ball_append (reader_boxes b)
    (store_boxes p b o.1)) (excursion_boxes o)) (return_boxes p o.1)) guide_boxes) fork_boxes

/-- **Every FAN station shape satisfies the station check**, for every parity, read bit and
output, read off the boxes. -/
theorem stationPos_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (stationPos p b o).all posOK = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨bx, hbx, hin⟩ := cover_station p b o (ofPos x) (List.mem_map_of_mem hx)
  exact posOK_of_box (stBoxes_ok p b o bx hbx) hin

theorem stationOK_all : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    stationOK p s b = true := by
  intro p s b
  have h : (stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).all posOK =
      true :=
    stationPos_ok p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)
  rw [← station_fst, all_map_any] at h
  exact h

end FanPos

open Tile.Construction.Passes.Fan.Driver in
/-- **FAN station templates**: `y ∈ [-1, 22]`, `z ∈ [-44, 7]`, and the station fact on the low
`x` face: `x = -1 ∧ z ≤ 0 → y ∈ {-1, 3}`. -/
theorem station_box (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ∀ q ∈ (fanDriver p).template s b,
      (-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3) := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (stationOK_all p s b) q hq)

/-- **The head**: `x ∈ [-3, 1]`, `y ∈ [8, 25]`, `z ∈ [-43, 11]`, and no head cell is a gate. -/
theorem head_box : ∀ j, j < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length →
    (-3 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ≤ 1 ∧
      8 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ≤ 25 ∧
      -43 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ≤ 11) ∧
    ∀ k : Fin 3, Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j ≠
      Tile.Checker.TreeStock.pos (-1) 18 (-(21 * (k.val : ℤ))) := by
  decide +kernel

end Literal

/-- Axis interpolation keeps the third coordinate between its endpoints. -/
theorem axisSegment_z_between (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ axisSegment a b) : min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2 := by
  by_cases hx0 : b.1 - a.1 = 0
  · by_cases hy0 : b.2.1 - a.2.1 = 0
    · by_cases hp : 0 < b.2.2 - a.2.2
      · have hlt : a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
            (a.1, a.2.1, a.2.2 + ((i + 1 : Nat) : Int))) := by
          simpa [axisSegment, hx0, hy0, hp, hlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn : i < (b.2.2 - a.2.2).natAbs := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
        simp only
        omega
      · have hz0 : b.2.2 - a.2.2 ≤ 0 := by omega
        have hnlt : ¬ a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun (i : Nat) =>
            (a.1, a.2.1, a.2.2 + (-1 + -(i : Int)))) := by
          simpa [axisSegment, hx0, hy0, hp, hnlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by ring, Int.natAbs_neg,
          Int.natAbs_of_nonneg (by omega)] at hn'
        simp only
        omega
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
      simpa [axisSegment, hx0] using hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **A polyline stays in every `y`/`z` box containing its corners.** -/
theorem polyline_yz_bounds (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (ylo yhi zlo zhi : Int) :
    (∀ q ∈ xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi) →
    ∀ q ∈ polyline xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hs
        have hz := axisSegment_z_between a b q hs
        have hyl := le_min ha.1 hb.1
        have hyu := max_le ha.2.1 hb.2.1
        have hzl := le_min ha.2.2.1 hb.2.2.1
        have hzu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

section Bases

end Bases

end Tile.Construction.Intake.DispEnvTail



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

/-- At the last generation the key is the final deposit. -/
theorem key_last (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation = lastGeneration run.original.bits) :
    run.key = .deposit (lastGeneration run.original.bits % 32) true false true := by
  rw [run_key_eq, hg]
  exact (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).2

/-- An idle key is not the last generation. -/
theorem lt_of_idle (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) {phase : ℕ}
    (hk : run.key = .idle phase) : run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- A continuing key is not the last generation. -/
theorem lt_of_continuing (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    (hk : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

theorem tdm_bitRun (j : Fin 3) :
    ∀ (s : (Engine.tdm j).State) (w : List Bool), (bitRun (Engine.tdm j).delta s w).1 = w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun]
    rw [tdm_bitRun j _ w]
    rfl

theorem tdm_output (j : Fin 3) (w : List Bool) : Engine.output (.tdm j) w = w :=
  tdm_bitRun j _ w

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Travel.Word
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms postSyms sTarget)

open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)

open Tile.Construction.Travel.TrvKey (Key Mode)

open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)

open Tile.Construction.Passes.Out.OutgoingSource (Engine)

theorem bitRun_travel (μ : Mode) : ∀ (s : Tile.Construction.Travel.TrvControl.State)
    (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.travel μ)) s w = tRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_travel μ (Tile.Construction.Travel.TrvControl.step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tRun, Engine.delta]
      rw [ih]
      rfl

/-- **TravelSymBridge-1.** The installed TRAVEL engine is `tRun` from its header state. -/
theorem engine_travel_eq_tRun (μ : Mode) (w : List Bool) :
    Engine.output (.travel μ) w = (tRun (initial μ) w).1 ∧
      Engine.finalState (.travel μ) w = (tRun (initial μ) w).2 := by
  have h := bitRun_travel μ (initial μ) w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem symBits_toT_sym (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : symBits (toT s) =
    encF s := by
  cases s <;> rfl

theorem symBits_append (l₁ l₂ : List Tile.Construction.Travel.RouteOK.Sym) :
    symBits (l₁ ++ l₂) = symBits l₁ ++ symBits l₂ := by
  simp [symBits]

/-- **TravelSymBridge-2.** -/
theorem symBits_toT (l : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    symBits (l.flatMap toT) = bits l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.flatMap_cons, symBits_append, ih, symBits_toT_sym,
          Tile.Construction.Select.SiteIndex.bits_cons]

theorem toT_cnts (c : List (Bool × Bool)) :
    (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2).flatMap toT =
        ctrSyms c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
      obtain ⟨b, a⟩ := x
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem toT_cbSyms_unstarred (ss : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → ss ≠ some j) →
    (Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs).flatMap toT =
        Tile.Construction.Travel.RouteOK.cbSyms cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hi : decide (ss = some i) = false := by
        simpa using h i le_rfl (by simp)
      have ih := toT_cbSyms_unstarred ss (i + 1) cs
        (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, hi, List.flatMap_cons,
          List.flatMap_append, toT_cnts, ih]
      rfl

theorem trvTail_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    trvTail { c with cb := x } { mk with sstar := y } = trvTail c mk := by
  simp only [trvTail, Tile.Construction.Chain.Word.recsFrom_cb,
      Tile.Construction.Chain.Word.recsFrom_sstar]
  rfl

/-- A rendered word with the star on the counter `ctr` is `trvWord`. -/
theorem render_toT_star (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = some pre.length) :
    (render c mk).flatMap toT = trvWord c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred (some pre.length) 0 pre (fun j _ h2 => by simp; omega)
  have h2 := toT_cbSyms_unstarred (some pre.length) (pre.length + 1) post
    (fun j h1 _ => by simp; omega)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    decide_true, Tile.Construction.Chain.Word.tailSyms, trvWord, trvTail, List.cons_append,
        List.append_assoc]
  rfl

/-- A rendered word with no star whose counter block is `pre ++ ctr :: post` is `trvWord0`. -/
theorem render_toT_none (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = none) :
    (render c mk).flatMap toT = trvWord0 c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred none 0 pre (fun j _ _ => by simp)
  have h2 := toT_cbSyms_unstarred none (pre.length + 1) post (fun j _ _ => by simp)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    Tile.Construction.Chain.Word.tailSyms, trvWord0, trvTail, List.cons_append, List.append_assoc]
  rfl

theorem slot_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    slot k j = Tile.Construction.Chain.Word.chainLast k := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem ctrOf_zero : ∀ (pb : List Bool), ctrOf pb 0 = pb.map fun b => (b, false)
  | [] => rfl
  | b :: pb => by simp [ctrOf, ctrOf_zero pb]

theorem spentC_slot (N k j : ℕ) (hs : slot k j < 15) :
    spentC ((seedCB N).getD (slot k j) []) = ctrOf (pbOf N k j) 0 := by
  rw [ctrOf_zero, pbOf, spentC, List.map_map]
  rfl

theorem preCB_succ (N k j : ℕ) (hs : slot k j < 15) :
    preCB N k (j + 1) = preCB N k j ++ [ctrOf (pbOf N k j) 0] := by
  have hl := seedCB_length N
  have hd : j < ((seedCB N).drop (sTarget k)).length := by
    simp only [List.length_drop, hl]; unfold slot at hs; omega
  rw [← spentC_slot N k j hs, preCB, preCB, List.take_succ_eq_append_getElem hd, List.map_append,
    List.append_assoc, List.getElem_drop, getD_eq_getElem' (by rw [hl]; exact hs)]
  rfl

theorem postCB_succ (N k j : ℕ) (hs : slot k j + 1 < 15) :
    postCB N k j = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) := by
  have hs' : slot k (j + 1) < 15 := by unfold slot at hs ⊢; omega
  have hl := seedCB_length N
  rw [← seedCB_slot N k (j + 1) hs', postCB, postCB,
    List.drop_eq_getElem_cons (by rw [hl]; exact hs), getD_eq_getElem' (by rw [hl]; exact hs')]
  rfl

/-- The block of the first pass of stage `0` is the canonical block. -/
theorem stageCB_first (N k : ℕ) (hs : slot k 0 < 15) :
    stageCB N k 0 (stageVal N k 0) = seedCB N := by
  have hl := seedCB_length N
  rw [stageCB, ← seedCB_slot N k 0 hs, preCB, postCB, List.take_zero, List.map_nil,
    List.append_nil, getD_eq_getElem' (by rw [hl]; exact hs)]
  simp only [slot, Nat.add_zero]
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

/-- `spend` as take / spent middle / drop. -/
theorem spend_split (l : List Ctr) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi < l.length) :
    Tile.Construction.Chain.Word.spend lo hi l =
      l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC ++
        spentC (l.getD hi []) :: l.drop (hi + 1) := by
  rw [getD_eq_getElem' hhi]
  apply List.ext_getElem
  · simp [Tile.Construction.Chain.Word.length_spend]; omega
  · intro i h1 h2
    simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
    by_cases ha : i < lo
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
      simp [show ¬ (lo ≤ i) by omega]
    · by_cases hb : i < hi
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop]
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [Tile.Construction.Chain.Word.zeroW, spentC]
        congr 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hc : i = hi
        · subst hc
          simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
          rw [if_pos ⟨by omega, le_rfl⟩]
          have : i - (min lo l.length + min (i - lo) (l.length - lo)) = 0 := by omega
          simp only [this, List.getElem_cons_zero, Tile.Construction.Chain.Word.zeroW, spentC]
        · have hlen : (l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC).length = hi := by
            simp; omega
          obtain ⟨t, ht⟩ : ∃ t, i - hi = t + 1 := ⟨i - hi - 1, by omega⟩
          simp only [hlen, ht, List.getElem_cons_succ, List.getElem_drop]
          rw [if_neg (by omega)]
          congr 1
          omega

/-- The final block of the last stage is `spend (sTarget k) (chainLast k) (seedCB N)`. -/
theorem stageCB_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    preCB N k j ++ ctrOf (pbOf N k j) 0 :: postCB N k j =
      Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
          (seedCB N) := by
  have hs : slot k j < 15 := slot_lt N k j (by omega)
  have hlast := slot_last N k j hj
  have hl := seedCB_length N
  rw [spend_split _ _ _ (by rw [← hlast]; unfold slot; omega) (by rw [hl, ← hlast]; exact hs),
    ← hlast, ← spentC_slot N k j hs, preCB, postCB]
  simp only [slot, Nat.add_sub_cancel_left, List.append_assoc]

/-- **StageWord.** -/
theorem stageWord_eq (c : Content) (mk : Marks) (N k j q : ℕ)
    (hj : j < (chainVals N k).length) :
    stageWord c mk N k j q =
      true :: symBits ((stageOf c mk N k j).word (stageVal N k j - q)) := by
  have hs := slot_lt N k j hj
  unfold stageWord
  rw [← symBits_toT, render_toT_star _ _ (preCB N k j) (ctrOf (pbOf N k j) (stageVal N k j - q))
    (postCB N k j) rfl (by simp [preCB_length N k j hs]), trvTail_eq]
  rfl

/-- The first TRAVEL word of chain `k` is LIFT₁'s output word (§1.3). -/
theorem stageWord_first (c : Content) (mk : Marks) (N k : ℕ) (hcb : c.cb = seedCB N) :
    stageWord c mk N k 0 0 = true :: bits (render c { mk with sstar := some (sTarget k) }) := by
  have hs : slot k 0 < 15 := slot_lt N k 0 (by rcases chain_shape N k with h | h | h <;> omega)
  unfold stageWord
  rw [Nat.sub_zero, stageCB_first N k hs, ← hcb]
  rfl

/-- **W4, decrement pass.** On pass `q < V_j` of stage `j` the installed TRAVEL engine (mode
`modeAt V_j q = D`) writes the word of pass `q + 1` and ends with `contD` (`V_j - q - 1 ≠ 0`)
or `contT`. -/
theorem travel_step (c : Content) (mk : Marks) (N k j q : ℕ) (hj : j < (chainVals N k).length)
    (hq : q < stageVal N k j) :
    Engine.output (.travel (modeAt (stageVal N k j) q)) (stageWord c mk N k j q) =
        stageWord c mk N k j (q + 1) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) q))
          (stageWord c mk N k j q)) =
        some (.live (if stageVal N k j - q - 1 ≠ 0 then .contD else .contT)) := by
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_keys_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS q hq
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS q hq.le
  have h1 := Tile.Construction.Travel.RouteOK.leg_run S V hS (q + 1) hq
  rw [h0, h1] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V q) (stageWord c mk N k j q)
  rw [eo, ef, stageWord_eq c mk N k j q hj, stageWord_eq c mk N k j (q + 1) hj]
  exact ⟨hout, hkey⟩

/-- **W4, exit to the next stage.** On pass `q = V_j` of a non-final stage `j` the engine (mode
`T`) writes the first word of stage `j + 1` and ends with `exitKey pk true`
(`nextD`/`delayD`/`tdmD`), `pk` the program key of the slot. -/
theorem travel_exit (c : Content) (mk : Marks) (N k j : ℕ) (hj : j + 1 < (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = false) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) = stageWord c mk N k (j + 1) 0 ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk true)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  have hs1 : slot k j + 1 < 15 := by
    have := slot_lt N k (j + 1) hj; unfold slot at this ⊢; omega
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hpost : S.post = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) :=
    postCB_succ N k j hs1
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_exit_move_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS
    pk _ _ hpost (by rw [hpre]; exact hpk) htdn
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS V le_rfl
  rw [h0] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  have hnz : anyW (ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1))) = true := by
    have hs' : slot k (j + 1) < 15 := slot_lt N k (j + 1) hj
    have hlt : stageVal N k (j + 1) < 2 ^ (pbOf N k (j + 1)).length :=
      (stageOK_canonical c mk N k (j + 1) hj).fits
    rw [Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hlt]
    simpa using (stageVal_pos N k (j + 1) hj).ne'
  rw [hnz] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', stageWord_eq c mk N k (j + 1) 0 hj, Nat.sub_zero]
  refine ⟨?_, hkey⟩
  rw [hout]
  show true :: symBits (trvWord c.dig.1 c.dig.2 (preCB N k j ++ [ctrOf (pbOf N k j) 0]) _ _ _) = _
  rw [← preCB_succ N k j hs]
  rfl

/-- **W4, the last exit.** On pass `q = V_j` of the last stage the engine (mode `T`) erases the
star and writes `render (spentContent k c) {mk with sstar := none}` (every working digit of the
chain's slots spent), ending with the TDN key `exitKey pk false`. -/
theorem travel_last (c : Content) (mk : Marks) (N k j : ℕ) (hcb : c.cb = seedCB N)
    (hj : j + 1 = (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = true) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) =
        true :: bits (render (Tile.Construction.Chain.Word.spentContent k c)
            { mk with sstar := none }) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk false)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hrun := Tile.Construction.Travel.RouteOK.term_pass_tdn S.x S.y S.pre (ctrOf S.pb 0) S.post
      S.tl pk
    hS.pre_lt (Tile.Construction.Travel.RouteOK.anyW_ctrOf_zero _) (by rw [hpre]; exact hpk) htdn
        hS.tail
  have hmT : modeAt V V = .T := by simp [modeAt]
  obtain ⟨hout, hkey⟩ := Tile.Construction.Travel.RouteOK.table_pass
      Tile.Construction.Travel.TrvCodebook.codebook .T
    (S.word 0) (exitKey pk false) (by rw [Tile.Construction.Travel.RouteOK.Stage.word, hrun])
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', Nat.sub_self, hmT]
  refine ⟨?_, hkey⟩
  have hcb' : (Tile.Construction.Chain.Word.spentContent k c).cb = S.pre ++ ctrOf S.pb 0 ::
      S.post := by
    simp only [Tile.Construction.Chain.Word.spentContent, hcb]
    exact (stageCB_last N k j hj).symm
  rw [hout, Tile.Construction.Travel.RouteOK.Stage.word, hrun]
  show true :: symBits (trvWord0 S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl) = _
  rw [← symBits_toT, render_toT_none _ _ S.pre (ctrOf S.pb 0) S.post hcb' rfl]
  have ht : trvTail (Tile.Construction.Chain.Word.spentContent k c) { mk with sstar := none } =
      trvTail c mk :=
    trvTail_eq c mk _ _
  rw [ht]
  rfl

end Tile.Construction.Travel.Word



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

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
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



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

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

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

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem fanWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.fanWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

/-- The station origin of a westward-pitch driver is `32 c` east of the first station. -/
theorem stationOrigin_coords {Lb : Type} [DecidableEq Lb]
    (D : Tile.Construction.Passes.Driver.Driver 3 Lb) (h0 : D.shift 0 = -32)
    (h1 : D.shift 1 = 0) (h2 : D.shift 2 = 0) (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 0 = 32 * (c : ℤ) ∧
      Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 1 = 0 ∧
        Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, len = c + 1 + k := ⟨len - c - 1, by omega⟩
  have e1 : c + 1 + k - 1 = c + k := by omega
  have e2 : c + k - c = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply] <;>
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp only [h0, h1, h2] <;> push_cast <;> ring

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

/-- Segment cells, either kind (`first` or not): `y ∈ [8,19]`, `z ∈ [-44,9]`. -/
theorem segment_yz_any (p first : Bool) (j : ℕ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label)
    (ha : a ∈ segmentPiece p first j) :
    8 ≤ a.1 1 ∧ a.1 1 ≤ 19 ∧ -44 ≤ a.1 2 ∧ a.1 2 ≤ 9 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hlower
      have hc : ∀ r ∈ lowerCorners first (routeColumn j),
          8 ≤ r.2.1 ∧ r.2.1 ≤ 19 ∧ -44 ≤ r.2.2 ∧ r.2.2 ≤ 9 := by
        cases first <;> simp [lowerCorners]
      have hq := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 8 19 (-44) 9 hc
        (point (lowerPoints first (routeColumn j)) i) (List.getElem_mem i.isLt)
      simpa [serialPiece, Tile.Checker.TreeStock.pos] using hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hwest
      simp [Tile.Checker.TreeStock.pos]
  · simp only [List.mem_singleton] at hfork
    subst a
    simp [Tile.Checker.TreeStock.pos]

/-- Tail cells at column `x`: `x ∈ [x, x+1]`, `y ∈ [2,8]`, `z ∈ [0,5]`. -/
theorem tail_box (p : Bool) (x : ℤ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label) (ha : a ∈ tailPiece p x) :
    x ≤ a.1 0 ∧ a.1 0 ≤ x + 1 ∧ 2 ≤ a.1 1 ∧ a.1 1 ≤ 8 ∧ 0 ≤ a.1 2 ∧ a.1 2 ≤ 5 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  have hmem : point (tailPoints x) i ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
      [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] :=
    List.dropLast_subset _ (List.getElem_mem i.isLt)
  have hxy := Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds _ x (x+1) 2 8
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  have hyz := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 2 8 0 5
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  simp only [serialPiece, Tile.Checker.TreeStock.pos]
  simp
  omega

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **RootCanon.** A dispatch root whose word is the live exit output of SELECT on the seed-counter
input `rowWord dig (seedCB n) (seedProbe n) p s` renders like `codeContent dig (seedCB n)
(seedProbe n)`, has LIVE `(p, s)`, and its chosen record is the exit's T ordinal. -/
theorem rootContent_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Transport.RenderFields.RenderedEq ρ.content
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) ∧
      ρ.live = (p, s) ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) ρ.chosen.val code.tiles.length
            0)) := by
  have hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  obtain ⟨j, hj, hout⟩ := select_exit_output code hcode exit hodd dig _ _ p s hp hfr hw
  have h := ρ.word_eq
  rw [hρ, hout] at h
  have h' := List.cons.inj h |>.2
  have hc := Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ h'
  obtain ⟨hlv, hjc⟩ := Tile.Construction.Transport.RenderFields.render_stage_marks h' hp.1 hp.2 hj
  refine ⟨hc.symm, hlv.symm, ?_⟩
  rw [hout, hjc]

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

@[simp] theorem toBool_ofBool (b : Bool) : (Parity.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- **UNIFORM relaunch.**  The final DELAY deposit relaunches TRAVEL at the
entry parity. -/
theorem delayNew_launch (run : DelayRun) {phase : ℕ} {b f : Bool}
    (hk : run.key = .deposit phase b f true) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) :
    uniformLaunch run.parity phase = run.entryParity := by
  have hG : run.generation = lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · exfalso
      obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
      rw [← run_key_eq, hk] at hph
      rcases hph with h | ⟨_, _, h⟩ <;> cases h
    · exact heq
  have hk' := key_last run hw hG
  rw [hk] at hk'
  injection hk' with hph
  have hmod : lastGeneration run.original.bits % 32 % 2 =
      lastGeneration run.original.bits % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold uniformLaunch DelayRun.parity
  rw [hph, hmod, hG]
  rcases Nat.mod_two_eq_zero_or_one (lastGeneration run.original.bits) with h | h <;>
    simp [h]

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- **A leg seam with the same rotation**: the frame after pass `i` of `ℓ`, shifted by
`v`, is pass `0` of `ℓ'`. -/
theorem legFrame_seam (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (i : ℤ) (v : Position 3)
    (hj : ℓ'.j = ℓ.j) (hT : ℓ'.T = ℓ.T) (hx : ℓ.ox + v 0 = ℓ'.ox)
    (hy : ℓ.y + 17 * i + v 1 = ℓ'.y) (hz : ℓ.z + ℓ.dz * i + v 2 = ℓ'.z) :
    (legFrame n b s ℓ i).shift v = legFrame n b s ℓ' 0 := by
  refine eq_legFrame (fun p => ?_) (by rw [hj]; rfl)
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply, hj, hT, ← hx, ← hy, ← hz]
  congr 2 <;> simp <;> ring

/-- **A DELAY turn**: the turned frame `⟨F₀.place K, 1 + F₀.turn⟩` of a pass-0 leg frame
is pass 0 of the next leg, turned once more, when the seam point matches. -/
theorem legFrame_turn (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (K : Position 3)
    (hj : ℓ'.j = ℓ.j + 1) (ho : ℓ.place 0 (ptOf K) = ℓ'.place 0 (0, 0, 0)) :
    (⟨(legFrame n b s ℓ 0).place K, 1 + (legFrame n b s ℓ 0).turn⟩ : NativeFrame) =
      legFrame n b s ℓ' 0 := by
  apply frame_ext
  · show (legFrame n b s ℓ 0).place K = place n b s (ℓ'.place 0 (0, 0, 0))
    rw [legFrame_place, ho]
  · apply Fin.ext
    simp only [legFrame, Fin.val_add, hj]
    show (1 % 4 + (ℓ.j + s) % 4) % 4 = (ℓ.j + 1 + s) % 4
    omega

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

/-- **TurnSeam**: a DELAY run entered at pass 0 of `ℓ` turns into pass 0 of `ℓ'`. -/
theorem delay_turn (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ ℓ' : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0)
    (hL : (run.original.bits.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n)
        (hj : ℓ'.j = ℓ.j + 1)
    (ho : ℓ.place 0 (ptOf (turnPoint n)) = ℓ'.place 0 (0, 0, 0)) :
    run.turnedFrame = legFrame n b s ℓ' 0 := by
  rw [← legFrame_turn n b s (turnPoint n) hj ho, ← hF]
  unfold Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame turnPoint
  rw [hL]

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame legFrame_seam turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

/-- **Seam**: a non-DELAY leg's pass `hi + 1` (the source handoff shift `(0, 17, dz)` of its
last pass) is the next leg's pass `0`. -/
theorem seam (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) (b : Position 3) (s : ℕ) :
    (legFrame n b s (legAt n bay idx) (legAt n bay idx).hi).shift
        (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) =
      legFrame n b s (legAt n bay (idx + 1)) 0 := by
  have h' : idx ≤ len bay - 2 := by omega
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h' <;>
          interval_cases idx)))
  all_goals first
    | exact absurd rfl (hd _)
    | (apply legFrame_seam <;>
        simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, Tile.Checker.TreeStock.pos,
          yF, Rz, hz] <;> ring)

/-- **DELAY turn**: a DELAY leg turns into the next leg
(`Tile.Construction.Passes.Out.OutgoingFrames.delay_turn`'s two premises). -/
theorem dly_turn (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ (legAt n bay (idx + 1)).j = (legAt n bay idx).j + 1 ∧
      (legAt n bay idx).place 0 (ptOf (turnPoint n)) = (legAt n bay (idx + 1)).place 0
          (0, 0, 0) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (refine ⟨by simp [len, segs], by simp only [legAt, chainLegAt, chainOf, chain1, chain3,
          List.getD_cons_succ, List.getD_cons_zero], ?_⟩
       simp only [legAt, chainLegAt, chainOf, chain1, chain3, List.getD_cons_succ,
          List.getD_cons_zero]
       refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
         simp [Leg.place, ptOf, turnPoint, Tile.Checker.TreeStock.pos,
             Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
           Tile.Construction.Model.Scale.px, T1, T31, T32, T33] <;> ring)

theorem seg_one (bay : Fin 3) : segAt bay 1 = .lift := by fin_cases bay <;> rfl

theorem seg_two (bay : Fin 3) : segAt bay 2 = .trv 0 := by fin_cases bay <;> rfl

/-- After DELAY `j` comes TRAVEL stage `j`. -/
theorem next_dly (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .trv j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.dly.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TDM `j` comes DELAY `j`. -/
theorem next_tdm (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .tdm j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .dly j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.tdm.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TRAVEL stage `j`: the program key of slot `slot k j + 1` names the next leg (a
non-final stage) or the stage is the chain's last and TDN follows. -/
theorem next_trv (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    idx + 1 < len bay ∧
      ((j + 1 < (chainVals n (chainK bay)).length ∧
          ((prog (slot (chainK bay) j + 1) = some .n ∧ segAt bay (idx + 1) = .trv (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .dly ∧ segAt bay (idx + 1) = .dly (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .tdm ∧ segAt bay (idx + 1) = .tdm (j + 1)))) ∨
       (j + 1 = (chainVals n (chainK bay)).length ∧ segAt bay (idx + 1) = .tdn ∧
          ∃ pk, prog (slot (chainK bay) j + 1) = some pk ∧ pk.isTdn = true ∧
            ∃ hoff : tdnOff bay < 12,
              Tile.Construction.Travel.TrvKey.receiver (Tile.Construction.Travel.RouteOK.exitKey pk
                  false) =
                .tdn ⟨tdnOff bay, hoff⟩)) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs;
       subst hs
       refine ⟨by simp [len, segs], ?_⟩
       first
         | (left; refine ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], ?_⟩
            first
              | (left; exact ⟨rfl, rfl⟩)
              | (right; left; exact ⟨rfl, rfl⟩)
              | (right; right; exact ⟨rfl, rfl⟩))
         | (right; exact ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], rfl, _, rfl, rfl, by
                  decide, rfl⟩))

end Tile.Construction.Passes.Out.OutgoingLegs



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

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem canonical_cb {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode
    ρ) :
    ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.2.2.1

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_cb (ρ : Root) (bay : Fin 3) : (cK ρ bay).cb = ρ.content.cb := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem copy_bitRun (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    ∀ (st : (Engine.copy j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.copy j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [copy_bitRun j _ w]
    rfl

theorem copy_output (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  copy_bitRun j _ w

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ (st : (Engine.tdn j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.tdn j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [tdn_bitRun j _ w]
    rfl

theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w :=
  tdn_bitRun j _ w

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem word_write_bits (w : WordVersion) (b : List Bool) : (w.write b).bits = b := rfl

theorem render_len (c : Content) (mk mk' : Marks) :
    (true :: bits (render c mk)).length = (true :: bits (render c mk')).length := by
  simp only [List.length_cons, Tile.Construction.Dispatch.Cube.len_render c mk mk']

theorem stoppable_of_render (c : Content) (mk : Marks) :
    Tile.Construction.Passes.Delay.Generation.Stoppable (true :: bits (render c mk)) := by
  refine ⟨rfl, ?_⟩
  have := Tile.Construction.Dispatch.Cube.six_n_le_render c mk
  simp only [List.length_cons]
  have h6 : 6 ≤ (bits (render c mk)).length := by
    simp only [render, Tile.Construction.Select.SiteIndex.bits_append,
        Tile.Construction.Select.SiteIndex.bits_cons,
      List.length_append]
    have : ∀ a b : Bool, (Tile.Construction.Select.Select.encF
        (Tile.Construction.Passes.Out.CarriedWord.Sym.B a b)).length = 6 := by
      intro a b; cases a <;> cases b <;> rfl
    have := this (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))
    omega
  omega

theorem phi_one (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 1 i = 1 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_one, passFlips]
  congr 1
  fin_cases bay <;> rfl

theorem phi_two (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 2 i = 4 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_two, passFlips]
  congr 1
  fin_cases bay <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

/-- **OUT → LIFT₁** (`bterm`), with W2. -/
theorem handoff_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    At n ρ bay s 1 0 ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨rfl, hfr, hkind, hbits⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
  cases piece
  case bterm word side odd exit =>
    simp only [SourcePiece.context, RunKind.out.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hout := Tile.Construction.Passes.Out.Word.bterm_output (side := ρ.side)
        (odd := !ρ.fanParity) word (cK ρ bay)
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hbits
      (framed_cK ρ bay) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ ρ.chosen.isLt)
      (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ ρ.chosen.isLt) (Nat.succ_pos _)
          ρ.chosen.isLt exit
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend, ?_, ?_,
        ?_⟩
    · rw [word_write_bits, hout, ← hlen, hbits]; exact render_len _ _ _
    · rw [phi_one]
      simp only [runBit, Tile.Construction.Passes.Out.OutgoingParity.toBool_ofBool]
      cases ρ.fanParity <;> rfl
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one]
      refine ⟨?_, Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩⟩
      · rw [hfr]
        exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                    bay; omega)
          (not_dly_out hseg) hhi hdz
      · rw [word_write_bits, hout]; rfl
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

theorem stageVal_pos' (n : ℕ) (bay : Fin 3) {j : ℕ} (hj : j < (chainVals n (chainId bay)).length) :
    modeAt (stageVal n (chainId bay) j) 0 = .D := by
  simp [modeAt, Tile.Construction.Travel.Word.stageVal_pos n _ j hj]

/-- **LIFT₁ → LIFT₂ → LIFT₃ → TRAVEL**, with W3 and FirstModeD. -/
theorem handoff_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hcases⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg
  rw [phi_one] at hbit
  rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩
  · cases piece
    case lift1 word p' key live =>
      simp only [SourcePiece.context, RunKind.lift1.injEq] at hkind hsend hlen hbits hbit
      subst hkind
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho := W3o (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      have hk := W3k (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      rw [digVal_cK] at ho hk
      rw [cK_cb, hcb, firstModeD, if_pos rfl] at hk
      have hbits' : word.bits = true :: bits (render (cK ρ bay) (mk0 ρ bay)) := hbits
      rw [hbits', hk] at live
      have hkey : key = .D := (Option.some.inj live).symm
      subst hkey
      refine ⟨1, 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output .lift1 word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 0 hdz
        · show Engine.output .lift1 word.bits = _
          rw [hbits', ho]; rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_zero, if_true, Option.some.injEq,
        HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, 2, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 0) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 1 hdz
        · show Engine.output (.copy 0) word.bits = _
          rw [copy_output]; exact hbits
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_one, one_ne_zero, if_false,
        Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : 0 < (chainVals n (chainId bay)).length := by
        rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
      refine ⟨2, 0, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend,
          ?_, ?_, ?_⟩
      · show (Engine.output (.copy 1) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_two]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_two]
        refine ⟨?_, Nat.zero_le _, ⟨p'.flip, ?_⟩, ?_⟩
        · rw [hfr]
          exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                      bay; omega)
            (not_dly_lift hseg) hhi hdz
        · rw [stageVal_pos' n bay hj]; rfl
        · show Engine.output (.copy 1) word.bits = _
          rw [copy_output, hbits]
          unfold wTrv
          rw [Tile.Construction.Travel.Word.stageWord_first _ _ _ _ (by rw [cK_cb, hcb])]
          rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)

theorem phi_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .trv j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_succ_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) :
    phi n bay (idx + 1) 0 = phi n bay idx (stageVal n (chainId bay) j) + 1 := by
  rw [phi_trv hseg]
  simp only [phi, phiBase_succ n bay hidx, hseg, segFlips]
  cases segAt bay (idx + 1) <;> simp [passFlips] <;> omega

/-- The DELAY run started at generation `0` by a handoff. -/
theorem dly_entry_clause {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx j : ℕ} (run : DelayRun)
    (hg : run.generation = 0) (hm : run.mode = .D) (hF : run.entryFrame = fr n ρ bay s idx 0)
    (hw : run.original.bits = wTrv n ρ bay j 0) :
    Clause n ρ bay s idx 0 ⟨run.word, .delay run⟩ run.entryFrame (.dly j) :=
  ⟨run, rfl, (run_frame_zero run hg).symm, hF, hg, hm, hw, by rw [hg]; exact Nat.zero_le _⟩

/-- **TRAVEL route handoffs** (W4): the next pass of the stage, or the next leg. -/
theorem handoff_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
  obtain ⟨hj, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  cases piece
  case travelRoute word p' mode key live =>
    simp only [SourcePiece.context, RunKind.travel.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    have hbits' : word.bits = stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i := hbits
    have hout : (SourcePiece.travelRoute word p' (modeAt (stageVal n (chainId bay) j) i) key
        live).output =
        Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i)) word.bits := rfl
    rw [hout] at h
    rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
    · -- a decrement pass
      obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j i hj hq
      rw [← hbits'] at ho hk
      rw [hk] at live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at live
      subst live
      rw [phi_trv hseg] at hbit
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i))
          word.bits).length =
          Tile.Construction.Model.Scale.wordLengthR5 n := by
              rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      split_ifs at h with hne
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_neg (by omega)]
    · -- the exit pass
      obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j)
          (stageVal n (chainId bay) j))) word.bits).length =
              Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      have hflip : ∀ x : Bool, x = p'.flip.toBool →
          x = xor (!ρ.fanParity) (oddB (phi n bay (idx + 1) 0)) := by
        intro x hx; rw [hx, toBool_flip', phi_succ_trv hidx hseg]; exact bit_flip hbit
      obtain ⟨hidx1, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 0) = fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_trv hseg) hhi hdz
      rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, hsegn, pk, hpk, htdn, hoff, hrec⟩
      · rcases hpk with ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          refine ⟨hfr', Nat.zero_le _, ⟨p'.flip, ?_⟩, ho⟩
          rw [stageVal_pos' n bay hj1]
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
          · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
            rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact hlen'
          · rw [hsegn]
            exact dly_entry_clause _ rfl rfl hfr' ho
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          exact ⟨hfr', by norm_num, p'.flip.toBool, rfl, ho⟩
      · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j
          hcb' hjl pk hpk htdn
        rw [← hbits'] at ho hk
        rw [hk] at live
        simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
            at live
        subst live
        unfold travelReceiver at h
        rw [hrec] at h
        simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

/-- **DELAY handoffs**: the next generation, or the final deposit's TRAVEL relaunch. -/
theorem handoff_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨run, hctx, hfr, hF, hg, hm, hw, hG⟩ := hcl
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hw]; exact stoppable_of_render _ _
  have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
    have h1 := hlen; rw [hctx] at h1
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
        _ at h1
    rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at h1
  rw [hctx] at hsend hbit
  rw [phi_dly hseg] at hbit
  simp only [runBit] at hbit
  cases piece
  case delayIdle run' phase key =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_idle run' hstop hG key
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayTail run' dep cont =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run' hstop hG cont
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayNew run' dep =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff] at h
    split at h
    next phase b f hk =>
      simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch run' hk hstop hG
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hidx hseg
      obtain ⟨-, hturnj, hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hidx
          hseg
      obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx1 hsegn
      have hF0 : run'.entryFrame = legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed
          ρ.word.sender) s
          (legAt n bay idx) 0 := by rw [hF]; unfold fr; simp
      have hturn : run'.turnedFrame = fr n ρ bay s (idx + 1) 0 := by
        rw [Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run' hF0 (by rw [holen]; rfl)
            hturnj hplace]
        unfold fr; simp
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show run'.original.bits.length = _; exact holen
      · show (Tile.Construction.Passes.Delay.Control.uniformLaunch run'.parity phase).toBool = _
        rw [hl, hbit]
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
      · rw [hsegn]
        refine ⟨hturn, Nat.zero_le _, ⟨Tile.Construction.Passes.Delay.Control.uniformLaunch
            run'.parity phase, ?_⟩, hw⟩
        rw [hm, stageVal_pos' n bay hj]; rfl
    next => simp at h
  all_goals first
    | (simp [SourcePiece.context] at hctx; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDM route handoffs**: the next TDM pass, or the DELAY entry after the third. -/
theorem handoff_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hi3, p, hkind, hbits⟩ := hcl
  obtain ⟨hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg
  rw [phi_tdm hseg] at hbit
  cases piece
  case tdmRoute word pass mode p' =>
    simp only [SourcePiece.context, RunKind.tdm.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · rw [phi_tdm hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by simp at hlt; omega, !p', rfl, ?_⟩
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi2 : i = 2 := by simp at hlt; omega
      subst hi2
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_tdm bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
          fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_tdm hseg) (by rw [hhi]; rfl) hdz
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
        rw [Tile.Construction.Passes.Delay.Word.stageRow_length]
        show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · show (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p')).toBool = _
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
        have hb := bit_flip hbit
        rw [show phiBase n bay idx + 3 = phiBase n bay idx + 2 + 1 by omega, ← hb]
        cases p' <;> rfl
      · rw [hsegn]
        refine dly_entry_clause _ rfl rfl hfr' ?_
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDN route handoffs**: the next TDN pass (pass `11` leaves the outgoing graph). -/
theorem handoff_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hoff, p, hkind, hbits⟩ := hcl
  obtain ⟨-, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg
  rw [phi_tdn hseg] at hbit
  cases piece
  case tdnRoute word pass p' =>
    simp only [SourcePiece.context, RunKind.tdn.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdn _) word.bits).length = _
        rw [tdn_output, hlen]
      · rw [phi_tdn hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz,
          by first | omega | (simp at hlt; omega), !p', rfl, ?_⟩
        show Engine.output (.tdn _) word.bits = _
        rw [tdn_output]; exact hbits
    · simp at h
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

end Handoff

/-- **Every outgoing handoff keeps `At`.** -/
theorem handoff_at (W3o : Lift1Output) (W3k : Lift1Key) {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact ⟨1, 0, handoff_out hA hseg h⟩
  | lift => exact handoff_lift W3o W3k hcb hA hseg h
  | trv j => exact handoff_trv hcb hA hseg h
  | dly j => exact handoff_dly hA hseg h
  | tdm j => exact handoff_tdm hA hseg h
  | tdn => exact handoff_tdn hA hseg h

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Labels.ForeignIntakeCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

include hcode in
/-- Canonical inventory records identify their index under the original
code validity condition; no uniqueness of raw tile encodings is assumed. -/
theorem recTile_injective (a b : Nat)
    (ha : 1≤a ∧ a≤code.tiles.length) (hb : 1≤b ∧ b≤code.tiles.length)
    (h : Tile.Construction.Select.CarriedWordSelection.recTile code a
        ha=Tile.Construction.Select.CarriedWordSelection.recTile code b hb) : a=b := by
  have he : (code.tiles.map code.decodeTile)[a-1]'(by simp only [List.length_map]; omega) =
      (code.tiles.map code.decodeTile)[b-1]'(by simp only [List.length_map]; omega) := by
    simpa only [List.getElem_map,Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt] using h
  have hi := (List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp he
  omega

end

end Tile.Construction.Labels.ForeignIntakeCoupling



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Dispatch.OriginalDispatchProgram
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OriginalDispatchProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

/-- The existing authenticated SELECT and receiver-claim ancestry fixes the
actual original physical dispatch program at the prospective sender. -/
theorem registered_prospective_original_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    d.source.root.word.bits = sel.root.word.bits ∧
    d.source.root.side = sel.root.side ∧
    d.source.root.parity = sel.root.parity ∧
    d.source.root.frame = sel.root.frame := by
  let ρ : Dispatch.Root := d.source.root

  -- The *registered* root retains a real selected station, last return,
  -- same-word binding, and full root-output equality.
  have hbind :
      SelectedRootBinding cert.ancestry.registration src ρ :=
    cert.ancestry.selected_root src d hreg
  obtain ⟨chosenOcc, terminalOcc, aRole, aFinal, lastChoice,
      hselected, hselectedEarlier, hterminalEarlier,
      hselectReg, hreturnReg, htakeA,
      hroleFinal, htakePrefixA, houtputA, hextra, hlast,
      hroleSender, hroleSide, hrest⟩ := hbind
  rcases hrest with
    ⟨hroleParity, hroleFrame, hfinalSide, hfinalParity, hfinalFrame⟩

  -- The registered SELECT role and the observed prospective TAKE each
  -- descend from an actual C'/D' and a registered claim in this history.
  obtain ⟨cdA, ctxA, idxA, hancA, hcdA, hwordA, hsideA,
      hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      chosenOcc aRole (some ρ.selected) hselectReg
  obtain ⟨claimA, hclaimAncA, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdA ctxA (.cd idxA) hcdA trivial

  obtain ⟨cdP, ctxP, idxP, hancP, hcdP, hwordP, hsideP,
      hoddP, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, hclaimAncP, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdP ctxP (.cd idxP) hcdP trivial

  have hsenderA : ctxA.receiver = ρ.word.sender := by
    calc
      ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = aRole.word.sender :=
        (congrArg WordVersion.sender hwordA).symm
      _ = ρ.word.sender := hroleSender

  have hsenderP : ctxP.receiver = sel.root.word.sender := by
    calc
      ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender :=
        (congrArg WordVersion.sender hwordP).symm
      _ = sel.context.receiver := by
        rw [sel.word_eq]
        rfl
      _ = x := sel.receiver_eq
      _ = sel.root.word.sender := sel.root_sender.symm

  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any
      cert.ancestry hclaimA hclaimP
      (hsenderA.trans (howner.trans hsenderP.symm))

  -- The original input, before SELECT writes any marks, is now fixed.
  have hactualInputWord : aFinal.word = sel.role.word := by
    calc
      aFinal.word = aRole.word := hroleFinal.symm
      _ = ctxA.selectWord := hwordA
      _ = ctxP.selectWord :=
        congrArg ReceiverContext.selectWord hctx
      _ = sel.role.word := hwordP.symm
  have hactualInput :
      aFinal.word.bits =
        Tile.Construction.Select.Payload.rowWord code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
          sel.p sel.s := by
    rw [hactualInputWord]
    exact sel.input

  have hactualEven : aFinal.odd = false := by
    calc
      aFinal.odd = ρ.parity := hfinalParity
      _ = aRole.odd := hroleParity.symm
      _ = false := hoddA

  -- Physical frame/side/parity are those of the unique receiver context.
  have hside : ρ.side = sel.root.side := by
    calc
      ρ.side = aRole.side := hroleSide.symm
      _ = ctxA.selectSide := hsideA
      _ = ctxP.selectSide :=
        congrArg ReceiverContext.selectSide hctx
      _ = sel.role.side := hsideP.symm
      _ = sel.root.side := sel.root_side.symm

  have hparity : ρ.parity = sel.root.parity := by
    calc
      ρ.parity = aRole.odd := hroleParity.symm
      _ = false := hoddA
      _ = sel.role.odd := sel.even.symm
      _ = sel.root.parity := sel.root_parity.symm

  have hframe : ρ.frame = sel.root.frame := by
    calc
      ρ.frame = aRole.frame := hroleFrame.symm
      _ = ctxA.selectFrame hcode hseed := hframeA
      _ = ctxP.selectFrame hcode hseed :=
        congrArg (fun c : ReceiverContext code =>
          c.selectFrame hcode hseed) hctx
      _ = sel.role.frame := hframeP.symm
      _ = sel.root.frame := sel.root_frame.symm

  -- Existing source-side decoded-value theorem for the prospective TAKE.
  obtain ⟨hpP, hdecP⟩ :=
    Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded cert sel

  -- Existing sender invariant at this *same actual* registered occurrence.
  have hinv :=
    Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      cert.ancestry src
  rw [hreg] at hinv
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src ρ at hinv
  obtain ⟨hanchoredA, hcanonicalA, a, ha, hchosenNumber,
      b, hb, w, hbacked⟩ := hinv
  have hdecA := w.represented_eq
  rw [cert.decode_eq, hb, howner, sel.root_sender] at hdecA
  have hrecEq :
      Tile.Construction.Select.CarriedWordSelection.recTile code a ha =
        Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val + 1) hpP :=
    Option.some.inj (hdecA.symm.trans hdecP)
  have hrecord :
      a = sel.root.chosen.val + 1 :=
    Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective
      (hcode := hcode) a (sel.root.chosen.val + 1)
      ha hpP hrecEq
  have hchosen :
      ρ.chosen.val = sel.root.chosen.val := by
    omega

  -- The root-content/output consumer preserves the ORIGINAL codeContent
  -- (including the digits, seed counters and probe) and the chosen mark.
  -- No final wFin or spent word appears anywhere in these expressions.
  let full (j : Nat) : List Bool :=
    true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (sel.p, sel.s) j code.tiles.length 0))

  have hfullA : aFinal.exit.output = full ρ.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode ρ aFinal.exit hactualEven
      sel.dig sel.p sel.s sel.hp hactualInput houtputA).2.2

  have hfullP : sel.exit.output = full sel.root.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode sel.root sel.exit sel.even
      sel.dig sel.p sel.s sel.hp sel.input sel.root_word).2.2

  have hbits : ρ.word.bits = sel.root.word.bits := by
    calc
      ρ.word.bits = aFinal.exit.output := houtputA
      _ = full ρ.chosen.val := hfullA
      _ = full sel.root.chosen.val := congrArg full hchosen
      _ = sel.exit.output := hfullP.symm
      _ = sel.root.word.bits := sel.root_word.symm

  exact ⟨hbits, hside, hparity, hframe⟩

end

end Tile.Construction.Dispatch.OriginalDispatchProgram



end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

/-- Under `At`, a DELAY context is its run's context. -/
theorem at_delay {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (run : DelayRun)
    (hk : ctx.kind = .delay run) : ctx = ⟨run.word, .delay run⟩ := by
  obtain ⟨-, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run', hctx, -⟩ := hcl
      subst hctx
      have : run' = run := by simpa using hk
      rw [this]
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

theorem delayEnd_context (run : DelayRun) :
    ∀ P ∈ delayEnd run, P.context = ⟨run.word, .delay run⟩ := by
  unfold delayEnd
  split
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  · intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · rfl
    · split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  · intro P hP; simp at hP

/-- Every piece of a pass has the pass's run context. -/
theorem pass_context (ctx : RunContext)
    (hw : ∀ run, ctx.kind = .delay run → ctx = ⟨run.word, .delay run⟩) :
    ∀ P ∈ passPieces ctx, P.context = ctx := by
  obtain ⟨w, k⟩ := ctx
  cases k with
  | out side odd =>
      intro P hP
      simp only [passPieces, outPieces] at hP
      split at hP
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hP
        rcases hP with ⟨c, rfl⟩ | rfl | rfl <;> rfl
      · simp at hP
  | lift1 p =>
      intro P hP
      simp only [passPieces, liftPieces] at hP
      split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  | copy p pass mode =>
      intro P hP; simp only [passPieces, List.mem_singleton] at hP; subst hP; rfl
  | travel p mode =>
      intro P hP
      simp only [passPieces, travelPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · split at hP
        · simp only [List.mem_singleton] at hP; subst hP; rfl
        · simp at hP
  | delay run =>
      have h := hw run rfl
      simp only [RunContext.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro P hP
      simp only [passPieces, delayPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · exact delayEnd_context run P hP
  | tdm pass mode p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl
  | tdn pass p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl

/-- **Every piece of the iteration satisfies `At`.** -/
theorem armFrom_at (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) :
    ∀ (k : ℕ) {idx i : ℕ} {ctx : RunContext} {f : NativeFrame},
      At n ρ bay s idx i ctx f →
      ∀ x ∈ armFrom k ctx f, ∃ idx' i', At n ρ bay s idx' i' x.1.context x.2
  | 0, _, _, _, _, _ => by intro x hx; simp [armFrom] at hx
  | k + 1, idx, i, ctx, f, hA => by
      intro x hx
      simp only [armFrom, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨P, hP, rfl⟩ | hx
      · exact ⟨idx, i, by rw [pass_context ctx (fun run hk => at_delay hA run hk) P hP]; exact hA⟩
      · split at hx
        next ctx' f' hnext =>
          unfold passNext at hnext
          obtain ⟨P, hP, hh⟩ := Option.bind_eq_some_iff.mp hnext
          have hPc := pass_context ctx (fun run hk => at_delay hA run hk) P
              (List.mem_of_getLast? hP)
          obtain ⟨idx', i', hA'⟩ :=
            handoff_at lift1Output lift1Key hcb (by rw [hPc]; exact hA) hh
          exact armFrom_at hcb k hA' x hx
        next => simp at hx

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The OUT entry**: the arm's first pass is pass `0` of leg `0` of the bay's chain. -/
theorem out_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s 0 0 (outCtx ρ bay fork) (ρ.bayFrame bay) := by
  obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
  have hturn : ρ.frame.turn.val = s % 4 := by
    have := congrArg (fun f : NativeFrame => f.turn.val) hs
    simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
    exact this
  refine ⟨s, hturn, ?_⟩
  refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
  · show (ρ.bayWord bay fork).bits.length = _
    rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
        Tile.Construction.Model.PayloadScale.r5C_add_two]
  · rw [phi_zero]; simp [runBit, oddB, outCtx]
  · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
    refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits ρ bay _⟩
    rw [hs]
    unfold fr; rw [legAt_zero]; rfl

/-- **Every piece of the arm satisfies `At`** at its frame. -/
theorem arm_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      ∀ x ∈ arm ρ bay fork, ∃ idx i, At code.tiles.length ρ bay s idx i x.1.context x.2 := by
  obtain ⟨s, hs, hA⟩ := out_at ha hc bay fork
  exact ⟨s, hs, armFrom_at (canonical_cb hc) _ hA⟩

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Dispatch.RootPhysicalFields
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.RootPhysicalFields

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

theorem original_bits_recover (a b : Root)
    (hw : a.word.bits = b.word.bits) :
    Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content ∧
      a.live = b.live ∧ a.chosen.val = b.chosen.val := by
  have hbits :
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n 0)) =
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n 0)) :=
    (List.cons.inj (a.word_eq.symm.trans (hw.trans b.word_eq))).2
  have hcontent : Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content :=
    Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ hbits
  have hlen :
      (a.content.tab a.live.1 a.live.2).length = a.content.n :=
    a.wellFormed a.live.1 a.live.2 a.firstLive a.lastLive
  have hchosen :
      a.chosen.val < (a.content.tab a.live.1 a.live.2).length := by
    rw [hlen]
    exact a.chosen.isLt
  obtain ⟨hlive, hj⟩ :=
    Tile.Construction.Transport.RenderFields.render_stage_marks hbits
      a.firstLive a.lastLive hchosen
  exact ⟨hcontent, hlive, hj⟩

/-- The reusable main theorem. Only four fields of the original Root
    are hypotheses. All other equalities are source consequences. -/
theorem physicalProgramEq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame) :
    PhysicalProgramEq a b := by
  obtain ⟨hc, hl, hj⟩ := original_bits_recover a b hw
  have hn : a.content.n = b.content.n := hc.1

  have hraw : ∀ k : Nat, a.rawPhaseWord k = b.rawPhaseWord k := by
    intro k
    have hr :
        Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) =
        Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k) := by
      calc
        _ = Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) :=
          Tile.Construction.Transport.RenderFields.render_congr hc _
        _ = _ := by rw [hl, hj, hn]
    change
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render a.content
          (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k)) =
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render b.content
          (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k))
    exact congrArg (fun x => true :: Tile.Construction.Select.SiteIndex.bits x) hr

  have hff : a.fupFirstFrame = b.fupFirstFrame := by
    simp only [Root.fupFirstFrame, hf, hn]
  have hfp : a.fupFirstParity = b.fupFirstParity := by
    simp only [Root.fupFirstParity, hp, hn]
  have hfanBits : a.fanWord.bits = b.fanWord.bits := by
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  have hfanFrame : a.fanFrame = b.fanFrame := by
    simp only [Root.fanFrame, hff]

  refine {
    contentRendered := hc
    live := hl
    chosenVal := hj
    count := hn
    rawPhase := hraw
    phaseWordBits := ?_
    phaseStart := ?_
    phaseKey := ?_
    phaseFrame := ?_
    phaseParity := ?_
    fupWordBits := ?_
    fupFirstFrame := hff
    fupFrame := ?_
    fupFirstParity := hfp
    fupParity := ?_
    fanWordBits := hfanBits
    fanFrame := hfanFrame
    fanParity := ?_
    fanStateAt := ?_
    fanFinalState := ?_
    bayWordBits := ?_
    bayFrame := ?_
  }
  · intro k
    change a.rawPhaseWord k = b.rawPhaseWord k
    exact hraw k
  · intro k
    have hargs : (a.side,a.parity,a.chosen.val) = (b.side,b.parity,b.chosen.val) :=
      Prod.ext hs (Prod.ext hp hj)
    exact congrArg (fun q : Fin 4 × Bool × Nat =>
      ((Tile.Construction.Align.Chain.phaseT q.1 q.2.1 k).phaseStart q.2.2 k).val) hargs
  · intro k
    simp only [Root.phaseKey, hj, hn]
  · intro k
    simp only [Root.phaseFrame, hf]
  · intro k
    simp only [Root.phaseParity, hp]
  · intro k
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  · intro k
    change a.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val) =
      b.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val)
    rw [hff]
  · intro k
    simp only [Root.fupParity, hfp]
  · simp only [Root.fanParity, hfp]
  · intro k
    simp only [Root.fanStateAt, hfanBits]
  · simp only [Root.fanFinalState, hfanBits]
  · intro bay fa fb
    change
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        a.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)) =
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        b.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay))
    rw [hfanBits]
  · intro bay
    change a.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay)) =
      b.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))
    rw [hfanFrame]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

theorem registered_prospective_physical_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    PhysicalProgramEq d.source.root sel.root := by
  obtain ⟨hw, hs, hp, hf⟩ :=
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel src d hreg howner
  exact physicalProgramEq_of_original _ _ hw hs hp hf

end Tile.Construction.Dispatch.RootPhysicalFields



end

-- source: Tile.Construction.Arm.Geometry
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Geometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Arm.Passes

section At

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame} {P : SourcePiece}

/-- `At` fixes the frame constraint of the piece. -/
theorem at_frameCompatible (hturn : ρ.frame.turn.val = s % 4)
    (hA : At n ρ bay s idx i P.context f) : P.FrameCompatible f := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  unfold SourcePiece.FrameCompatible
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, hkind, -⟩ := hcl
      obtain ⟨rfl, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
      rw [hkind]
      show f.turn = _
      rw [← ρ.frame_eq, hfr]
      apply Fin.ext
      show ((legAt n bay 0).j + s) % 4 = ρ.frame.turn.val
      rw [legAt_zero, hturn]
      simp [Tile.Construction.Passes.Out.OutgoingFrames.bayLeg]
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;> rw [hp] <;> trivial
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp]; trivial
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, -⟩ := hcl
      rw [hctx]
      exact hfr
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial

/-- `At` words are nonempty. -/
theorem at_word_ne (hA : At n ρ bay s idx i P.context f) : P.context.word.bits ≠ [] := by
  intro h
  have hlen := hA.2.2.1
  rw [h] at hlen
  have := two_le_L n
  simp at hlen
  omega

end At

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **Every arm move is the move of an `O[ρ,bay]` occurrence.** -/
theorem armMoves_O {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed
    ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ armMoves ρ bay fork) :
    ∃ x : Occurrence, O_at code hcode hseed ρ bay x ∧ x.position = m.1 ∧ x.tile = m.2 := by
  obtain ⟨s, hs, hat⟩ := arm_at ha hc bay fork
  unfold armMoves at hm
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
  unfold Tile.Construction.Intake.DeliveryMoves.placed at hm
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm0
  obtain ⟨idx, i, hA⟩ := hat x hx
  refine ⟨mkOcc x.1 x.2 (at_frameCompatible hs hA) (at_word_ne hA) ⟨j, hj⟩,
    ⟨ha, hc, s, hs, idx, i, hA⟩, ?_, ?_⟩
  · show x.2.place ((x.1.moves x.2.turn)[j]'hj).1 = _
    rw [hjm]
  · show ((x.1.moves x.2.turn)[j]'hj).2 = _
    rw [hjm]

end Tile.Construction.Arm.Geometry



end

end

-- source: Tile.Construction.Passes.Out.OutgoingSamePath
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingSamePath

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

theorem fr_mod {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' : ℕ} (h : s % 4 = s' % 4) (idx i : ℕ) :
    fr n ρ bay s idx i = fr n ρ bay s' idx i := by
  unfold fr legFrame
  congr 1
  · funext k
    simp only [Tile.Construction.Chain.RetentionHome.place, Tile.Construction.Model.Scale.rot, h]
  · ext
    simp only
    omega

theorem clause_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) :
    ∀ g, Clause n ρ bay s idx i ctx f g → Clause n ρ bay s' idx i ctx f g := by
  intro g hc
  cases g <;> simp only [Clause] at hc ⊢ <;> simpa only [fr_mod h] using hc

theorem at_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) (hA : At n ρ bay s idx i ctx f) :
    At n ρ bay s' idx i ctx f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, clause_s h _ hA.2.2.2.2⟩

section Iter

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

end Iter

section Main

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

end Main

section Registered

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

end Registered

end Tile.Construction.Passes.Out.OutgoingSamePath



end

end

-- source: Tile.Construction.Intake.DeliveryRootBox
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryRootBox

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Dispatch.Cube

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

omit h in
theorem root_point_rpt (u : Position 3) {U : ℤ}
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        64)
    (h1 : -1 ≤ u 1 ∧ u 1 ≤ U) (h2 : -1 ≤ u 2 ∧ u 2 ≤ 80) : RPt code root U (root.frame.place u) :=
  ⟨u, h0, h1, h2, rfl⟩

theorem fan_point_rpt (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place q) := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  rw [fanFrame_place]
  apply root_point_rpt <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

theorem fanStation_rpt (col : Fin root.fanWord.bits.length) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanStation root col).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt col.val)
      (root.fanWord.bits[col.val]'col.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ col.isLt
  apply fan_point_rpt h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_rpt (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_rpt h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_rpt h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_rpt h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_rpt (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_rpt h <;> omega

theorem fanGate_rpt (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : StringMove} (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_rpt h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

omit h in
theorem piece_rpt {P : SourcePiece} {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ pieceMoves P) {U : ℤ}
    (hP : ∀ a ∈ P.moves, RPt code P.root U (P.frame.place a.1)) : RPt code P.root U m.1 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact hP a ha

/-- Every FAN move is a root-frame point of row `≤ 17n+212`. -/
theorem fanMoves_rpt (bay : Fin 3) :
    ∀ m ∈ fanMoves root bay, RPt code root (17 * (root.content.n : ℤ) + 212) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        exact piece_rpt hm (fun a ha => fanStation_rpt h col ha)
      · exact piece_rpt hm (fun a ha => fanReset_rpt h _ ha)
    · exact piece_rpt (List.mem_of_mem_take hm) (fun a ha => fanHead_rpt h _ ha)
  · exact piece_rpt hm (fun a ha => fanGate_rpt h _ bay ha)

end Trunk

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

end Select

end

end Tile.Construction.Intake.DeliveryRootBox



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

/-- Source rotations are injective, via the checked native quarter turn. -/
theorem rot_injective (s : Nat) : Function.Injective
    (fun u : Tile.Construction.Model.Scale.Pt => Tile.Construction.Model.Scale.rot u s) := by
  intro u v he
  have hv := congrArg Tile.Construction.Chain.RetentionHome.vec he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.vec_rot,
      Tile.Construction.Passes.Out.OutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow (s%4)) hv
  have hp := congrArg ptOf hw
  rcases u with ⟨ux,uy,uz⟩
  rcases v with ⟨vx,vy,vz⟩
  simpa [ptOf,Tile.Construction.Chain.RetentionHome.vec] using hp

/-- The original per-leg clause bounds the pass index in its actual leg.
DELAY retains its original word and last-generation bound. -/
theorem at_pass_le_hi {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    (i : Int) ≤ (legAt n bay idx).hi := by
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg).2.1]
    have hi0 : i = 0 := hcl.1
    omega
  | lift =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.1]
    rcases hcl.2 with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> norm_num
  | trv j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg).2.1]
    exact_mod_cast hcl.2.1
  | tdm j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg).1]
    obtain ⟨-,hi,-⟩ := hcl
    omega
  | tdn =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg).2.1]
    obtain ⟨-,hi,-⟩ := hcl
    omega
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,hg,-,-,hG⟩ := hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg).1]
    have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
      rw [hctx] at hlen
      change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
          run.generation).length = _ at hlen
      rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
    have hlast := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits) n
        holen
    have hG' : (run.generation : Int) ≤ (Tile.Construction.Passes.Delay.Generation.lastGeneration
        run.original.bits : Int) := by
      exact_mod_cast hG
    rw [←hg]
    exact hG'.trans (le_of_eq hlast)

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Arm.CrossBay
section

set_option autoImplicit false

namespace Tile.Construction.Arm.CrossBay

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Arm.TightBox (TightSeg LiftB)

/-- Chain of bay `0`, leg `0`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 0).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `1`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 1).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `2`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 2).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `3`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 3).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `4`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 4).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `0`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 0).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `1`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 1).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `2`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 2).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `3`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 3).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `4`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 4).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `0`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 0).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `1`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 1).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `2`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 2).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `3`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 3).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `4`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 4).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `5`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_5 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 5).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 5) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 5).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `6`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_6 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 6).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 6) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 6).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

theorem cross_0_1 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (0 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) a).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_0_1_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_4 n c i j u v hc hi0 hi hj0 hj hu hv

theorem cross_0_2 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (0 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) a).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_0_2_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_4 n c i j u v hc hi0 hi hj0 hj hu hv

theorem cross_1_2 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) a).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_1_2_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_4 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_5 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_6 n c i j u v hc hi0 hi hj0 hj hu hv

/-- **Legs of different bays are apart**, for tight source cells. -/
theorem cross_ne (n : ℕ) (b b' : Fin 3) (hb : b ≠ b') (a c : ℕ)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len b)
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len b') (i j : ℤ)
    (u v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt n b a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n b' c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt b a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt b' c) v) :
    (legAt n b a).place i u ≠ (legAt n b' c).place j v := by
  fin_cases b <;> fin_cases b'
  · exact absurd rfl hb
  · exact cross_0_1 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact cross_0_2 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact fun h => cross_0_1 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact absurd rfl hb
  · exact cross_1_2 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact fun h => cross_0_2 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact fun h => cross_1_2 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact absurd rfl hb

/-- **Actual outgoing passes of different bays of one sender never share a site** (same quarter
turn modulo `4`). -/
theorem at_cross_ne {n : ℕ} {ρ ρ' : Root} {b b' : Fin 3} {s s' idx i idx' j : ℕ}
    {P Q : SourcePiece} {f g : NativeFrame} {a q : StringMove}
    (hA : At n ρ b s idx i P.context f) (hB : At n ρ' b' s' idx' j Q.context g)
    (hsend : ρ'.word.sender = ρ.word.sender) (hs : s % 4 = s' % 4) (hb : b ≠ b')
    (ha : a ∈ P.moves f.turn) (hq : q ∈ Q.moves g.turn) : f.place a.1 ≠ g.place q.1 := by
  intro he
  have hB' := Tile.Construction.Passes.Out.OutgoingSamePath.at_s hs.symm hB
  have hta := (Tile.Construction.Arm.TightLeg.at_source_tight hA ha).2
  have htb := (Tile.Construction.Arm.TightLeg.at_source_tight hB' hq).2
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB'] at he
  unfold fr at he
  rw [hsend, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place,
      Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  have hl := Tile.Construction.Arm.Consistent.rot_injective s
      (Tile.Construction.Passes.Out.WindowGate.place_inj he)
  exact cross_ne n b b' hb idx idx' hA.1 hB.1 (i : ℤ) (j : ℤ) _ _ (Nat.cast_nonneg _)
    (Tile.Construction.Arm.Consistent.at_pass_le_hi hA) (Nat.cast_nonneg _)
    (Tile.Construction.Arm.Consistent.at_pass_le_hi hB') hta htb hl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **P9.** Outgoing occurrences of two roots with the same sender and quarter turn, on
different bays, sit at different positions. -/
theorem o_cross_ne {ρ ρ' : Root} {b b' : Fin 3}
    {z z' : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (hO : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ b z)
    (hO' : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ' b' z')
    (hsend : ρ'.word.sender = ρ.word.sender) (hturn : ρ'.frame.turn = ρ.frame.turn)
    (hb : b ≠ b') : z.position ≠ z'.position := by
  obtain ⟨-, -, s, hs, idx, i, hA⟩ := hO
  obtain ⟨-, -, s', hs', idx', j, hB⟩ := hO'
  have hm : z.localMove ∈ z.source.moves z.frame.turn := List.getElem_mem _
  have hm' : z'.localMove ∈ z'.source.moves z'.frame.turn := List.getElem_mem _
  have h4 : s % 4 = s' % 4 := by rw [← hs, ← hs', hturn]
  exact at_cross_ne hA hB hsend h4 hb hm hm'

end Tile.Construction.Arm.CrossBay



end

-- source: Tile.Construction.Arm.RootApart
section

set_option autoImplicit false

namespace Tile.Construction.Arm.RootApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Arm.TightBox (TightSeg LiftB)

/-- Every leg of the chain of bay `0` misses the root-frame delivery box. -/
theorem root_leg_0 (N : ℕ) (c : ℕ) (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len
    (0 : Fin 3)) (i : ℤ)
    (v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (0 : Fin 3) c).hi)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz N) (segAt (0 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2)) - 81 + x,
        -(17 * Tile.Construction.Chain.RetentionHome.hz N) - 39 + y, z) ≠
      (legAt N (0 : Fin 3) c).place i v := by
  have hp := Tile.Construction.Chain.Footprint.params N
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le N
  have hR : Tile.Construction.Chain.Footprint.Rz N = (N : ℤ) + 14 := by
    simp [Tile.Construction.Chain.Footprint.Rz, Tile.Construction.Model.Scale.passRows]
  intro he
  have ex := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have ey := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have ez := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

/-- Every leg of the chain of bay `1` misses the root-frame delivery box. -/
theorem root_leg_1 (N : ℕ) (c : ℕ) (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len
    (1 : Fin 3)) (i : ℤ)
    (v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (1 : Fin 3) c).hi)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz N) (segAt (1 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2)) - 81 + x,
        -(17 * Tile.Construction.Chain.RetentionHome.hz N) - 39 + y, z) ≠
      (legAt N (1 : Fin 3) c).place i v := by
  have hp := Tile.Construction.Chain.Footprint.params N
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le N
  have hR : Tile.Construction.Chain.Footprint.Rz N = (N : ℤ) + 14 := by
    simp [Tile.Construction.Chain.Footprint.Rz, Tile.Construction.Model.Scale.passRows]
  intro he
  have ex := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have ey := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have ez := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

/-- Every leg of the chain of bay `2` misses the root-frame delivery box. -/
theorem root_leg_2 (N : ℕ) (c : ℕ) (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len
    (2 : Fin 3)) (i : ℤ)
    (v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (2 : Fin 3) c).hi)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz N) (segAt (2 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2)) - 81 + x,
        -(17 * Tile.Construction.Chain.RetentionHome.hz N) - 39 + y, z) ≠
      (legAt N (2 : Fin 3) c).place i v := by
  have hp := Tile.Construction.Chain.Footprint.params N
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le N
  have hR : Tile.Construction.Chain.Footprint.Rz N = (N : ℤ) + 14 := by
    simp [Tile.Construction.Chain.Footprint.Rz, Tile.Construction.Model.Scale.passRows]
  intro he
  have ex := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have ey := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have ez := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

theorem root_leg (N : ℕ) (b : Fin 3) (c : ℕ) (hc : c <
    Tile.Construction.Passes.Out.OutgoingLegs.len b) (i : ℤ)
    (v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N b c).hi)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz N) (segAt b c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (Tile.Construction.Chain.RetentionHome.Lz N - 2)) - 81 + x,
        -(17 * Tile.Construction.Chain.RetentionHome.hz N) - 39 + y, z) ≠
      (legAt N b c).place i v := by
  fin_cases b
  · exact root_leg_0 N c hc i v hi0 hi hv x y z hx hy hz
  · exact root_leg_1 N c hc i v hi0 hi hv x y z hx hy hz
  · exact root_leg_2 N c hc i v hi0 hi hv x y z hx hy hz

theorem segAt_zero (b : Fin 3) : segAt b 0 = .out := by fin_cases b <;> rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **An actual outgoing pass misses the delivery root box.** The pass belongs to a root `ρ'`
with the sender and quarter turn of the anchored root `ρ`; the box height is `17n+195`, or
`17n+212` when the pass is not an OUT pass. -/
theorem at_rpt_apart {ρ ρ' : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code
    hcode hseed ρ)
    {b : Fin 3} {s idx i : ℕ} {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At code.tiles.length ρ' b s idx i P.context f) (ha : a ∈ P.moves f.turn)
    (hsend : ρ'.word.sender = ρ.word.sender) (hturn : ρ.frame.turn.val = s % 4) {U : ℤ}
    (hU : U ≤ 17 * (code.tiles.length : ℤ) + 195 ∨
      (segAt b idx ≠ .out ∧ U ≤ 17 * (code.tiles.length : ℤ) + 212))
    {p : Position 3} (hp : Tile.Construction.Intake.DeliveryRootBox.RPt code ρ U p) : p ≠
        f.place a.1 := by
  obtain ⟨u, h0, h1, h2, rfl⟩ := hp
  obtain ⟨s0, hs0, hpl⟩ := Tile.Construction.Passes.Out.OutgoingFrames.root_frame_place hanch
  intro he
  have hta := (Tile.Construction.Arm.TightLeg.at_source_tight hA ha).2
  have hhi := Tile.Construction.Arm.Consistent.at_pass_le_hi hA
  have hidx := hA.1
  rw [hpl, Tile.Construction.Arm.Consistent.at_frame_eq hA] at he
  unfold fr at he
  rw [hsend, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  have hr := Tile.Construction.Passes.Out.WindowGate.place_inj he
  have h4 : s % 4 = s0 % 4 := hturn.symm.trans hs0
  have hrot : Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b idx).place (i : ℤ)
      (ptOf a.1)) s =
      Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b idx).place (i : ℤ) (ptOf a.1))
          s0 := by
    unfold Tile.Construction.Model.Scale.rot; rw [h4]
  rw [hrot] at hr
  have hl := Tile.Construction.Arm.Consistent.rot_injective s0 hr
  have hC : (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) =
      Tile.Construction.Chain.RetentionHome.Lz code.tiles.length - 2 := by
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L code.tiles.length
    simp only [Tile.Construction.Chain.RetentionHome.Lz, Tile.Construction.Model.PayloadScale.r5C]
    omega
  have hy : -1 ≤ u 1 ∧ (u 1 ≤ 17 * (code.tiles.length : ℤ) + 195 ∨
      (1 ≤ idx ∧ u 1 ≤ 17 * (code.tiles.length : ℤ) + 212)) := by
    refine ⟨h1.1, ?_⟩
    rcases hU with hU | ⟨hne, hU⟩
    · exact Or.inl (h1.2.trans hU)
    · refine Or.inr ⟨?_, h1.2.trans hU⟩
      rcases Nat.eq_zero_or_pos idx with h | h
      · exact absurd (h ▸ segAt_zero b) hne
      · exact h
  rw [hC] at h0 hl
  exact root_leg code.tiles.length b idx hidx (i : ℤ) (ptOf a.1) (Nat.cast_nonneg _) hhi hta
    (u 0) (u 1) (u 2) h0 hy h2 hl

end Tile.Construction.Arm.RootApart



end

-- source: Tile.Construction.Intake.OwnOutgoingPreApart
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnOutgoingPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at)

open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **AMB-O, outgoing sources on another bay.** No old occurrence registered as an outgoing
occurrence of the source block on a bay `b ≠ bay` sits on a site of the delivery prefix
`pre sel bay fork`. -/
theorem outgoing_pre_apart_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ z : Occurrence, (cert.ancestry.registration o).source = .outgoing z →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      ∀ (src : cert.history.NonseedOccurrence)
          (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
        (b : Fin 3), (cert.ancestry.registration src).source = .dispatch d →
      O_at code hcode hseed d.source.root b z → b ≠ bay →
      (cert.history.placement o).position = a.1 → False := by
  intro a ha o z hreg hown src d b hsrc hO hb hpos
  rw [hreg] at hown
  change z.owner = sel.root.word.sender at hown
  have n := (cert.ancestry.registration o).node_eq
  rw [hreg] at n
  have hzp : z.position = a.1 := by
    have h1 := congrArg Prod.fst n
    simp only [AuthSource.move] at h1
    rw [h1, hpos]
  have hO' := hO
  obtain ⟨hanch', hcan', s, hs, idx, i, hA⟩ := hO
  have howner : d.source.root.word.sender = sel.root.word.sender := hA.2.1.symm.trans hown
  have hPE := Tile.Construction.Dispatch.RootPhysicalFields.registered_prospective_physical_program
      cert sel src d
    hsrc howner
  have hfr :=
      (Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel
    src d hsrc howner).2.2.2
  have hturn : sel.root.frame.turn.val = s % 4 := by rw [← hfr]; exact hs
  have hm : z.localMove ∈ z.source.moves z.frame.turn := List.getElem_mem _
  have hsite : a.1 = z.frame.place z.localMove.1 := hzp.symm
  have hn := Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_n sel.canonical
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · rcases Tile.Construction.Intake.DeliveryRootBox.delivery_rpt sel bay a hd with hr | hf
    · rw [hn] at hr
      exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm howner hturn
          (Or.inl le_rfl) hr
        hsite
    · by_cases hout : segAt b idx = .out
      · exact fan_apart_transfer hPE hanch' hcan' bay b hs hA hout hm a hf hsite
      · have hr := Tile.Construction.Intake.DeliveryRootBox.fanMoves_rpt sel.anchored bay a hf
        rw [hn] at hr
        exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm howner hturn
          (Or.inr ⟨hout, le_rfl⟩) hr hsite
  · obtain ⟨y, hOy, hypos, -⟩ :=
      Tile.Construction.Arm.Geometry.armMoves_O sel.anchored sel.canonical bay fork harm
    exact Tile.Construction.Arm.CrossBay.o_cross_ne hOy hO' howner (by rw [hfr]) (Ne.symm hb)
      (hypos.trans hzp.symm)

end Tile.Construction.Intake.OwnOutgoingPreApart



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.OwnOutgoingPreApart in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at) in
open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef),
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ z : Occurrence, (cert.ancestry.registration o).source = .outgoing z →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      ∀ (src : cert.history.NonseedOccurrence)
          (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
        (b : Fin 3), (cert.ancestry.registration src).source = .dispatch d →
      O_at code hcode hseed d.source.root b z → b ≠ bay →
      (cert.history.placement o).position = a.1 → False :=
  @Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart_proof
end
