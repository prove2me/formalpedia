-- Prove2me | solution 1 for Tile.Construction.Arm.Serial.armMoves_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:18:12.225439+00:00
-- url     : https://prove2.me/submissions/1f726f68-bfee-4477-8599-0d67191c25a3

import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Theorems.hex_35.hex_b5.Thm_Tile_Construction_Arm_Parents_pass_at_serial
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_24.hex_c1.Thm_Tile_Construction_Passes_Lift_PaintLiftPass_lift1_pass_head
import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_fc.hex_1d.Thm_Tile_Construction_Passes_Lift_PaintLiftPass_lift1_pass_chain
import Theorems.hex_bd.hex_da.Thm_Tile_Construction_Passes_Lift_PaintLiftPass_copyLU_zm
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq
import Theorems.hex_f8.hex_b1.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_chain
import Theorems.hex_92.hex_98.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copyLU_zm_lift3
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier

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

-- source: Tile.Construction.Passes.Tdn.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Core

theorem nextLaunch_before_last (j : Fin 11) (p : Parity) :
    nextLaunch j.castSucc p = lo j.succ (!p) 3 := by
  have hj : (j.castSucc : Pass).val < 11 := j.isLt
  rw [nextLaunch, dif_pos hj]
  apply congrArg (fun q : Pass => lo q (!p) 3)
  apply Fin.ext
  rfl

end Tile.Construction.Passes.Tdn.Core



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

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The final outgoing assignment is unmasked when its face differs from
incoming. This is the terminal source-fidelity condition. -/
theorem serialTile_final_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : ¬i.val+1 < xs.length) (d : Direction 3) (g : Label)
    (hfinal : finalPort = some (d,g))
    (hno : toward (point xs i) (prior xs producer i) ≠ d) :
    serialTile xs producer incoming edge finalPort i d = some g := by
  simp [serialTile,hn,hfinal,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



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

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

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

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- The source incoming and outgoing assignments never mask one another. -/
theorem head_ports_distinct : ∀ i, headIncoming i ≠ headOutgoing i := by decide

/-- The final source cell exposes the reader directly above it. -/
theorem head_final_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ¬i.val+1 < (headPoints (-1) 0).length →
      headPosition i = pos (-1) 18 0 ∧ headOutgoing i = zp ∧
      nbr (headPosition i) (headOutgoing i) = pos (-1) 18 1 := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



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

-- source: Tile.Construction.Passes.Delay.HeadConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.HeadIndexed

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

open Tile.Construction.Passes.Delay.SerialClassifier

/-- At the last head cell the outgoing face launches the next reader. -/
theorem head_final_output (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : ¬i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i zp = some (nextLaunch μ p k) := by
  simp only [headTile]
  apply serialTile_final_out _ _ _ _ _ i hi zp _ rfl
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

end Tile.Construction.Passes.Delay.HeadConsumer



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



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

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

theorem bterm_launch_eq_lift1_lu (side : Fin 4) (parity : Bool) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile (liftParity parity)
        Tile.Construction.Passes.Lift.Lft1Control.initial b .lu zm =
      some (launchSpell side parity .bterm) := by
  cases parity <;> rfl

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

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

end SourcePass

theorem comp_spellW_of_noShear (h : String → String) (g : LL → String) (l : LL)
    (hl : noShearL l = true) : h (spellW g l) = spellW (h ∘ g) l := by
  cases l <;> first | rfl | simp [noShearL] at hl

theorem noShear_all : ∀ (p : Parity) (b w : Bool), noShearOK p b w = true := by decide

/-- **The copy stations are the local stations, copy-spelled.** -/
theorem copyStation_eq (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool) :
    Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b =
      (stationL p b b).map (relabelMove (spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell
          j mu ∘
        baseL p Tile.Construction.Passes.Lift.CopyFamily.identityState b))) := by
  rw [stationL, ← shearMoves_relabel]
  unfold Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece
    Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece
  rw [stationPiece_eq, Tile.Construction.Passes.Lift.CopyFamily.identity_written, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hns := (List.all_eq_true.mp (noShear_all p b b)) m hm
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, relabel, Option.map_map]
  cases ht : m.2 e with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Function.comp_apply]
    exact congrArg some (comp_spellW_of_noShear _ _ l (allLab_sound hns e l ht))

theorem spellG2_tag (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (p : Parity) (s : State) (b : Bool)
        (l : LL) :
    spellG2 j mu (tag p s b l) =
      spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ baseL p s b) l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- **LIFT_2/LIFT_3 stations are LIFT_1 driver templates**: at the identity
state, with the copy spelling, the driver's template is the copy pass's
sheared station, translated. -/
theorem template_copy (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (v : Position 3) (b : Bool) :
    (liftDriver (relabel (spellG2 j mu)) p v).template
        Tile.Construction.Passes.Lift.CopyFamily.identityState b =
      (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map
          (translateMove v) := by
  rw [copyStation_eq, ← ents_map]
  simp only [liftDriver, Tile.Construction.Passes.Lift.CopyFamily.identity_written, List.map_map]
  congr 1
  funext en
  simp only [Function.comp_apply, relabelMove, relabel_relabel]
  congr 3
  funext l
  exact spellG2_tag j mu p _ b l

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

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L relabel_tile2 readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF allLab_sound readerTile_cur guardSet)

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

theorem serial_nil : Serial [] := fun _ h => absurd h (by simp)

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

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

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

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

/-- Replacing the second move by one at the same cell showing the same labels on
every nonblank face keeps a bond. -/
theorem Bonds.replace_right {a b b' : SMove} (h : Bonds a b) (hpos : b'.1 = b.1)
    (hface : ∀ (e : Direction 3) (l : String), b.2 e = some l → b'.2 e = some l) : Bonds a b' := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, by rw [he, hpos], ?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b'.2 e.opposite)
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b.2 e.opposite) at hb
  obtain ⟨l, ha, hbl, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  rw [ha, hface e.opposite l hbl]
  simp [GluePhysics.bond, Tile.Construction.Platform.TileNumbering.glue]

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

-- source: Tile.Construction.Passes.Lift.PaintLiftRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove relabel_relabel tx t0Tile spellG)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR routeSys luTileR luE eT eLo eW eH headE allE routeM mvS sh32 segG headM routeR txR TR LoR WR HR BR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- The LU stand-in of the next pass, spelled: the launch on `-z` only. -/
theorem lu_spelled (p : Parity) (k : RouteKey) :
    relabel (spellR p k) luTileR = fun e => if e = zm then some (nextLaunch p k) else none := by
  funext e
  simp only [luTileR, relabel]
  split_ifs <;> rfl

end

end Tile.Construction.Passes.Lift.PaintLiftRoute



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- A zero `x`-shift is the identity. -/
theorem tx_zero (m : SMove) : tx (32 * ((0 : ℕ) : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [tx, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The LIFT_1 → LIFT_2 seam**: the last move of the LIFT_1 pass bonds to
LIFT_2's actual first LU at `(-1, 18, 8)`. -/
theorem lift1_lift2_bond (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ [])
    (hk : finalRouteKey (stationRun p initial 0 bits).2 = some k) (a : SMove)
    (ha : (shearedPass p k bits).getLast? = some a) :
    Bonds a (P (-1, 18, 8), copyLU p.flip 0 (decide (k = .T))) := by
  have hlast := BondChain.last_bonds _ _ a (lift1_pass_chain p k bits hb hk) ha
  refine Bonds.replace_right hlast rfl ?_
  intro e l hl
  change relabel (spellR p k) luTileR e = some l at hl
  rw [lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst he
    rw [Option.some.injEq] at hl
    subst hl
    exact copyLU_zm p k
  · rw [if_neg he] at hl
    cases hl

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step identity_written copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove relabel_relabel ents exitCell exitTile t0Tile routeG allShapes readerTileL liftDriver tx lastOf template_copy)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU tx_zero)

noncomputable section

theorem translateMove_zero (m : SMove) : translateMove (0 : Position 3) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  simp [Position.translate_apply]

/-- **The copy station is the LIFT_1 local station spelled by `spellG2`.** -/
theorem copy_station_spelled (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (ents p b (written identityState b)).map
        (fun en => (P en.c, relabel (spellG2 j mu ∘ tag p identityState b) en.t)) =
      Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b := by
  have h := template_copy p j mu 0 b
  simp only [liftDriver] at h
  rw [List.map_congr_left (fun m _ => translateMove_zero m), List.map_id',
    List.map_congr_left (fun m _ => translateMove_zero m), List.map_id'] at h
  rw [← h]
  apply List.map_congr_left
  intro en _
  rw [relabel_relabel]

/-- The reader LU's tag does not depend on the read bit. -/
theorem lu_tag_indep (p : Parity) (b : Bool) :
    relabel (tag p identityState b) (readerTileL false .lu) =
      relabel (tag p identityState false) (readerTileL false .lu) :=
  Tile.Construction.Passes.Lift.Lift1J.relabel_tag'_cur
      (Tile.Construction.Passes.Lift.Lift1J.readerTile_cur false .lu) p identityState b false _ _

/-- The copy station starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_station_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).head? =
        some (P (-1, 1, 1), copyLU p j mu) := by
  obtain ⟨en, hh, hc, ht⟩ := (allShapes p b (written identityState b)).head
  rw [← copy_station_spelled, List.head?_map, hh, Option.map_some, hc, ht, ← relabel_relabel,
    lu_tag_indep]
  rfl

/-- The copy station list of a nonempty word starts with the copy LU. -/
theorem copyStationsAt_head (p : Parity) (j : Pass) (mu : Mode) (i : ℕ) (b : Bool)
    (w : List Bool) :
    (copyStationsAt p j mu i (b :: w)).head? =
      some (tx (32 * (i : ℤ)) (P (-1, 1, 1), copyLU p j mu)) := by
  show ((Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map
      (tx (32 * (i : ℤ))) ++ _).head? = _
  rw [List.head?_append, List.head?_map, copy_station_head]
  rfl

/-- The LU stand-in of the next pass, with the copy spelling. -/
theorem copy_lu_spelled (p : Parity) (j : Pass) (mu : Mode) :
    relabel (spellWR (copyBase p j mu)) luTileR = fun e =>
      if e = zm then some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) else
                      none := by
  funext e
  simp only [luTileR, relabel]
  split_ifs <;> rfl

/-- The copy pass starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_pass_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (w : List Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu (b :: w)).head? =
        some (P (-1, 1, 1), copyLU p j mu) := by
  rw [copy_pass_eq p j mu (b :: w) (by simp), List.head?_append, copyStationsAt_head, tx_zero]
  rfl

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

/-- **The LIFT_2 → LIFT_3 seam**: the last move of a copy pass `0` bonds to
LIFT_3's actual first LU at `(-1, 18, 8)`. -/
theorem lift2_lift3_bond (p : Parity) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) (a : SMove)
    (ha : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 0 mu bits).getLast? = some a) :
    Bonds a (P (-1, 18, 8), copyLU p.flip 1 mu) := by
  have hlast := BondChain.last_bonds _ _ a (copy_pass_chain p 0 mu bits hb) ha
  refine Bonds.replace_right hlast rfl ?_
  intro e l hl
  change relabel (spellWR (copyBase p 0 mu)) luTileR e = some l at hl
  rw [copy_lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst he
    rw [Option.some.injEq] at hl
    subst hl
    exact copyLU_zm_lift3 p mu
  · rw [if_neg he] at hl
    cases hl

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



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

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF allLab_sound readerTile_cur guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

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

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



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

/-- Equal nonblank faces form a unit bond under the installed R5 physics. -/
theorem unit_bond_of_faces (u v : PhysicalTile 3 String) (e : Direction 3) (g : String)
    (hu : u e = some g) (hv : v e.opposite = some g) :
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e = 1 := by
  change Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) = 1
  rw [hu,hv,GluePhysics.bond_same]
  rfl

theorem newTile_mem_star (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    newTile a j i ∈ starInventory.stock :=
  (mem_star_iff _).mpr (Or.inr ((mem_N_iff _).mpr ⟨a,j,i,rfl⟩))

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

/-- Final deposits use the source gate's intrinsic tag one, followed once
by the outer frame. Their actual receiver is the TRAVEL initial LU. -/
theorem final_contact (a : Params) (j : Fin 4) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first true) :
    newTile a j (lastIndex a) ∈ starInventory.stock ∧
    Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
        (uniformLaunch a.2.1 ph) ∈
      starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (newTile a j (lastIndex a))
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
          (uniformLaunch a.2.1 ph))
      zp = 1 := by
  have hv := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
    a.2.2.val ph bit first true hk
  obtain ⟨hb,hfirst⟩ := hv.2.2.2 rfl
  have hk' : key a = .deposit ph true false true := by simpa only [hb,hfirst] using hk
  have hm : Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
      (uniformLaunch a.2.1 ph) ∈ starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
            (1 : Fin 4)+j))) := by
    rw [Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre]
    exact Finset.mem_singleton_self _
  obtain ⟨hstock,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre (I := starInventory)).mp hm
  refine ⟨newTile_mem_star a j _,hstock,?_⟩
  have hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (zp,.gate a.1 (uniformLaunch a.2.1 ph)) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk']
  have hout := newTile_last_output a j zp (.gate a.1 (uniformLaunch a.2.1 ph)) hf
    (final_last_geometry a ph hk').2
  rw [frame_zp,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] at hout
  exact unit_bond_of_faces _ _ _ _ hout hface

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

/-- A good step of the reference system is a port step (its bonds are port equality). -/
theorem portStep_of_good {B : Finset (Position 3)} {pred : Position 3}
    {a b : PhysicalMove 3 Port}
    (h : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred a b) : PortStep a b := by
  obtain ⟨out, h1, h2, -⟩ := h
  have hm : b.2 ∈ incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys a.2 out := by
    rw [h2]; exact Finset.mem_singleton_self _
  rw [mem_incomingTiles] at hm
  obtain ⟨p, hb, ha, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Passes.Out.BtermLiftJ.refPh _ _).mp hm.2
  exact ⟨out, p, h1, ha, hb⟩

theorem portChain_of_good {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (l : List (PhysicalMove 3 Port)),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred l → PortChain l
  | _, [], _ => fun _ h => absurd h (by simp)
  | _, [_], _ => fun _ h => absurd h (by simp)
  | _, a :: b :: rest, ⟨hs, hr⟩ => by
    intro i h
    cases i with
    | zero => exact portStep_of_good hs
    | succ i =>
      have := portChain_of_good a.1 (b :: rest) hr i
        (by simp only [List.length_cons] at h ⊢; omega)
      simpa using this

theorem PortChain.last {l : List (PhysicalMove 3 Port)} {x : PhysicalMove 3 Port}
    (h : PortChain (l ++ [x])) (i : Nat) (hi : i + 1 = l.length) :
    PortStep (l[i]'(by omega)) x := by
  have := h i (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at this
  have hx : (l ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
    rw [List.getElem_append_right (by omega)]
    simp [hi]
  rw [hx] at this
  exact this

/-- The keyed return with its LU is a port chain. -/
theorem route_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.routeM m) :=
  portChain_of_good _ _ (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

/-- **The last body cell launches the LU**: its `+z` face is `launch`, toward `(-1,18,1)`. -/
theorem body_last (m : Nat) (i : Nat) (hi : i + 1 =
    (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).length) :
    nbr ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).1
        Tile.Construction.Family.SelectKeyedRoute.zp =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
          Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∧
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).2
        Tile.Construction.Family.SelectKeyedRoute.zp = some Port.launch := by
  have hr := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at hr
  obtain ⟨out, p, h1, h2, h3⟩ := hr.last i hi
  have h3' : Tile.Construction.Passes.Out.BtermLiftJ.luTile out.opposite = some p := h3
  unfold Tile.Construction.Passes.Out.BtermLiftJ.luTile at h3'
  split_ifs at h3' with hd
  have hout : out = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [← Direction.opposite_opposite out, hd]; rfl
  subst hout
  refine ⟨h1, ?_⟩
  rw [h2, ← Option.some.inj h3']

theorem placed_returnMoves {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
        (f : NativeFrame) :
    placed f exit.returnMoves = (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (word.bits.length - 1)).map
      fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            m.2)) := by
  simp only [placed, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves,
    List.map_map]
  rfl

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

theorem getElem_map_eq {α β : Type} {l' : List β} {l : List α} {g : α → β} (e : l' = l.map g)
    (i : Nat) (h : i < l'.length) :
    l'[i]'h = g (l[i]'(by subst e; simpa using h)) := by
  subst e; simp

/-- **The last return cell launches**: for any tile `tb` whose `-z` face is the spelled launch,
the last placed return cell links `tb` at `(-1,18,1)` of the return frame. -/
theorem return_launch {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (tb : PhysicalTile 3 String)
    (htb : tb Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key))
    (i : Nat) (hi : i + 1 = (placed f exit.returnMoves).length) :
    SLink ((placed f exit.returnMoves)[i]'(by omega))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
            tb) := by
  have hlen : (placed f exit.returnMoves).length =
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).length := by
    rw [placed_returnMoves, List.length_map]
  rw [getElem_map_eq (placed_returnMoves exit f) i]
  obtain ⟨h1, h2⟩ := body_last (word.bits.length - 1) i (by omega)
  have := frame_sLink f
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).1
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0))
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2) tb
    Tile.Construction.Family.SelectKeyedRoute.zm
    (by rw [← h1]; exact nbr_nbr_opposite _ Tile.Construction.Family.SelectKeyedRoute.zp)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key) htb
    (show (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2)
        Tile.Construction.Family.SelectKeyedRoute.zp = _ by rw [GlueLift.liftTile_apply, h2]; rfl)
  rw [hT] at this
  exact this

end Tile.Construction.Return.KeyedReturnLinks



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

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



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

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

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

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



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

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

@[simp] theorem toBool_flip (p : Parity) : p.flip.toBool = !p.toBool := by
  cases p <;> rfl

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

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

end Pieces

end Tile.Construction.Passes.Delay.Cube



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

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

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

theorem adv_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  have hi : i = 0 := by
    have hcl := hA.2.2.2.2; rw [hseg] at hcl; exact hcl.1
  obtain ⟨h0, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg
  exact ⟨1, 0, Or.inr ⟨by omega, rfl⟩, handoff_out hA hseg h⟩

theorem adv_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨1, 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨1, 2, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨2, 0, Or.inr ⟨rfl, rfl⟩, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                              bay; omega, hsend, ?_, ?_, ?_⟩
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

theorem adv_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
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
        refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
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

theorem adv_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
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

theorem adv_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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

/-- **Every outgoing handoff advances the index and keeps `At`.** -/
theorem adv_at {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact adv_out hA hseg h
  | lift => exact adv_lift lift1Output lift1Key hcb hA hseg h
  | trv j => exact adv_trv hcb hA hseg h
  | dly j => exact adv_dly hA hseg h
  | tdm j => exact adv_tdm hA hseg h
  | tdn => exact adv_tdn hA hseg h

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

/-- An `At` context of the OUT leg is pass `0` of leg `0`. -/
theorem at_out {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (hseg : segAt bay idx = .out) :
    idx = 0 ∧ i = 0 := by
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  exact ⟨(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg).1, hcl.1⟩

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

/-- TRAVEL: the route key of an `At` pass is live (W4). -/
theorem trv_live (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {j : ℕ}
    (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) (hiV : i ≤ stageVal n (chainId bay) j) :
    ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
      (.travel (modeAt (stageVal n (chainId bay) j) i)) (wTrv n ρ bay j i)) = some (.live key) := by
  obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
  · exact ⟨_, (Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i
      hj hq).2⟩
  · obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
    obtain ⟨-, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
    rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, -, pk, hpk, htdn, -⟩
    · rcases hpk with ⟨hpk, -⟩ | ⟨hpk, -⟩ | ⟨hpk, -⟩ <;>
        exact ⟨_, (Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n (chainId bay)
            j hj1 _
          hpk rfl).2⟩
    · exact ⟨_, (Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n (chainId bay) j
        hcb' hjl pk
        hpk htdn).2⟩

/-- DELAY: the last piece of a bounded generation hands off to an outgoing context. -/
theorem delayEnd_last (run : DelayRun) (hstop : Tile.Construction.Passes.Delay.Generation.Stoppable
    run.original.bits)
    (hG : run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration
        run.original.bits) (f : NativeFrame) :
    ∃ P, (delayEnd run).getLast? = some P ∧ ∃ ctx' f', P.handoff f = some (.outgoing ctx' f') := by
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  rcases Nat.lt_or_eq_of_le hG with hlt | heq
  · obtain ⟨ph, hk | ⟨b, f0, hk⟩⟩ :=
      (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
    · rw [← hkey] at hk
      unfold delayEnd
      split
      next ph' h' => exact ⟨_, rfl, _, _, rfl⟩
      next ph' b' f' fin h' => rw [hk] at h'; cases h'
      next h' => rw [hk] at h'; cases h'
    · rw [← hkey] at hk
      have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by rw [hk]; rfl
      unfold delayEnd
      split
      next ph' h' => rw [hk] at h'; cases h'
      next ph' b' f' fin h' =>
        rw [dif_pos hc]
        exact ⟨_, rfl, _, _, rfl⟩
      next h' => rw [hk] at h'; cases h'
  · have hk := Tile.Construction.Passes.Delay.Generation.key_last run hstop heq
    have hc : ¬ Tile.Construction.Passes.Delay.West.continuing run.key = true := by
      rw [hk]; simp [Tile.Construction.Passes.Delay.West.continuing]
    unfold delayEnd
    split
    next ph' h' => rw [hk] at h'; cases h'
    next ph' b' f' fin h' =>
      rw [dif_neg hc]
      refine ⟨.delayNew run ⟨ph', b', f', fin, h'⟩, rfl, ?_⟩
      simp only [SourcePiece.handoff]
      split
      next => exact ⟨_, _, rfl⟩
      next hne => exact (hne _ _ _ hk).elim
    next h' => rw [hk] at h'; cases h'

theorem travelReceiver_outgoing (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) :
    ∃ ctx' f', travelReceiver w p key frame = .outgoing ctx' f' := by
  unfold travelReceiver
  split <;> exact ⟨_, _, rfl⟩

/-- **The last piece of an `At` pass**: its handoff is outgoing, or it is `tdnRoute 11`. -/
theorem pass_last (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx : RunContext}
    (hA : At n ρ bay s idx i ctx f) (hout : segAt bay idx = .out → OutLive ctx) :
    ∃ P, (passPieces ctx).getLast? = some P ∧
      ((∃ ctx' f', P.handoff f = some (.outgoing ctx' f')) ∨
        (segAt bay idx = .tdn ∧ tdnOff bay + i = 11 ∧
          ∃ w p, P = .tdnRoute w ⟨11, by omega⟩ p)) := by
  have hA' := hA
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  obtain ⟨w, k⟩ := ctx
  cases hseg : segAt bay idx with
  | out =>
      have hex := hout hseg
      rw [hseg] at hcl
      obtain ⟨-, -, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      have hex' := hex _ _ rfl
      refine ⟨.bterm w ρ.side (!ρ.fanParity) (Classical.choice hex'), ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp only [passPieces, outPieces, dif_pos hex', List.getLast?_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some_or]
  | lift =>
      rw [hseg] at hcl
      obtain ⟨-, hcases⟩ := hcl
      rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ |
          ⟨rfl, ⟨p, hkind⟩, hbits⟩ <;> simp only at hkind hbits <;> subst hkind
      · have hk := lift1Key (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
        have hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
            (Engine.finalState .lift1 w.bits) = some key := by
          rw [hbits]; exact ⟨_, hk⟩
        refine ⟨.lift1 w p hex.choose hex.choose_spec, ?_, Or.inl ⟨_, _, rfl⟩⟩
        simp only [passPieces, liftPieces, dif_pos hex, List.getLast?_singleton]
      · exact ⟨.copy w p 0 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
      · exact ⟨.copy w p 1 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
      simp only at hkind hbits
      subst hkind
      have hlive : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
          (.travel (modeAt (stageVal n (chainId bay) j) i)) w.bits) = some (.live key) := by
        rw [hbits]; exact trv_live hcb hidx hseg hiV
      refine ⟨.travelRoute w p _ hlive.choose hlive.choose_spec, ?_, Or.inl ?_⟩
      · simp only [passPieces, travelPieces, dif_pos hlive, List.getLast?_append,
          List.getLast?_singleton, Option.some_or]
      · obtain ⟨c', f'', hr⟩ := travelReceiver_outgoing
          (w.write (SourcePiece.travelRoute w p _ hlive.choose hlive.choose_spec).output) p
          hlive.choose (f.shift (Tile.Checker.TreeStock.pos 0 17 0))
        exact ⟨c', f'', by show some (travelReceiver _ _ _ _) = _; rw [hr]⟩
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, -, -, hw, hG⟩ := hcl
      simp only [RunContext.mk.injEq] at hctx
      obtain ⟨rfl, rfl⟩ := hctx
      have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
        rw [hw]; exact stoppable_of_render _ _
      obtain ⟨P, hP, hh⟩ := delayEnd_last run hstop hG f
      refine ⟨P, ?_, Or.inl hh⟩
      simp only [passPieces, delayPieces, List.getLast?_append, hP, Option.some_or]
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdmRoute w ⟨i, h3⟩ false p, ?_, Or.inl ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · simp only [SourcePiece.handoff]
        split <;> exact ⟨_, _, rfl⟩
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdnRoute w ⟨tdnOff bay + i, hoff⟩ p, ?_, ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · by_cases h11 : tdnOff bay + i < 11
        · left
          simp only [SourcePiece.handoff]
          rw [dif_pos h11]
          exact ⟨_, _, rfl⟩
        · right
          refine ⟨rfl, by omega, w, p, ?_⟩
          have : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]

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

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- Facewise equality with the installed DELAY renderer. The fixed source
gate's taggedSpell tag (possibly F1) is retained by boundaryRendered.
This is not plainTile, nor Tile.Construction.Frames.Frozen.tile of an untagged String tile. -/
theorem rotated_delay_tile (j : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val)
      (GlueLift.liftTile
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) t) =
    delayTile j t := by
  funext e
  change (t ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection e)).map
    (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) =
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j t e
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  rfl

/-- Exactly the expression emitted by the real SourcePiece and placed:
the *tile* is delayTile f.turn; the *position* includes columnOrigin before
outer rotation/translation. No modification of its six-face function. -/
theorem delayFrameMap_apply
    (f : NativeFrame) (v : Position 3)
    (m : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :
    (delayFrameMap f v).apply m =
      (f.place (Position.translate v m.1), delayTile f.turn m.2) := by
  simp only [delayFrameMap, Tile.Construction.Passes.Lift.PaintChain.MoveMap.comp_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel_apply]
  rw [rotated_delay_tile]
  rfl

theorem bondChain_serial (l : List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (hc : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial l := by
  intro i hi
  obtain ⟨e, hp, hb⟩ :=
    Tile.Construction.Passes.Lift.PaintChain.bondChain_index l hc i hi
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((l[i]'(by omega)).2 e) ((l[i + 1]'hi).2 e.opposite) at hb
  obtain ⟨g, hleft, hright, _⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine Tile.Construction.Intake.DeliveryLinks.sLink_of_port e.opposite ?_ g hright ?_
  · change nbr (l[i + 1]'hi).1 e.opposite = (l[i]'(by omega)).1
    rw [← hp]
    exact nbr_nbr_opposite _ _
  · simpa only [Direction.opposite_opposite] using hleft

/-- A source DELAY face match keeps both full rendered tiles and the
original native frame. This includes the gate's exceptional frame tag. -/
theorem delay_frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) (e : Direction 3)
    (hp : nbr pa e=pb) (l : Tile.Construction.Passes.Delay.Core.Label)
    (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,delayTile f.turn ta) (f.place pb,delayTile f.turn tb) := by
  have hbond : 0 < bondStrength refDly.glue.interactionLaw ta tb e := by
    change 0 < refDly.glue.bond (ta e) (tb e.opposite)
    rw [ha,hb,GluePhysics.bond_same]
    exact refDly_pos l
  have hm := (delayFrameMap f 0).bonds (pa,ta) (pb,tb) e hp hbond
  have hs := bondChain_serial
    [(delayFrameMap f 0).apply (pa,ta),(delayFrameMap f 0).apply (pb,tb)] ⟨hm,trivial⟩
    0 (by simp)
  change SLink ((delayFrameMap f 0).apply (pa,ta))
    ((delayFrameMap f 0).apply (pb,tb)) at hs
  simpa only [delayFrameMap_apply,Position.translate,zero_add] using hs

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam serial_append_of_seam seam_congr)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The first move of a nonempty first block persists under concatenation. -/
theorem head_append_nonempty (l r : List Move) (hl : l ≠ []) :
    (l++r).head?=l.head? := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => rfl

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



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

end At

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Arm.Geometry



end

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

/-- The LIFT source control and the installed literal bit iteration retain
the same final state; positions and parity do not change the control fold. -/
theorem lift_stationRun_state (p : Tile.Construction.Passes.Delay.Control.Parity)
    (bits : List Bool) :
    ∀ (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i : Nat),
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p s i bits).2=(bitRun
          (Engine.delta .lift1) s bits).2 := by
  induction bits with
  | nil => intro s i;rfl
  | cons b bs ih =>
    intro s i
    exact ih (Tile.Construction.Passes.Lift.Lft1Control.step s b) (i+1)

/-- Every scheduled source word has the protocol's positive word length. -/
theorem at_bits_nonempty {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
        ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The OUT BTERM list is exactly its retained exit's keyed return. -/
theorem bterm_source (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    (SourcePiece.bterm w side odd ex).moves turn=(Tile.Construction.Arm.Passes.toCbp
        ex).returnMoves := rfl

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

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

/-- The original outgoing schedule supplies the live TRAVEL route key;
there is no additional route-liveness premise on the scheduled consumer. -/
theorem travel_at_live {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {f : NativeFrame} (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.travel p mode⟩
        f) :
    ∃ k, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits)=some
        (.live k) := by
  have hcl := hA.2.2.2.2
  cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | out =>
    rw [hseg] at hcl
    cases hcl.2.2.1
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨p',hp⟩,-⟩ | ⟨-,⟨p',hp⟩,-⟩ | ⟨-,⟨p',hp⟩,-⟩ <;> cases hp
  | trv j =>
    rw [hseg] at hcl
    obtain ⟨-,hiV,⟨p',hkind⟩,hbits⟩ := hcl
    simp only [Tile.Construction.Passes.Out.OutgoingSource.RunKind.travel.injEq] at hkind
    obtain ⟨rfl,rfl⟩ := hkind
    rw [hbits]
    exact Tile.Construction.Arm.Passes.trv_live hcb hA.1 hseg hiV
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-⟩ := hcl
    cases congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
  | tdm j =>
    rw [hseg] at hcl
    obtain ⟨-,h3,p',hp,-⟩ := hcl
    cases hp
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-,h3,p',hp,-⟩ := hcl
    cases hp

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

/-- A positive bond of the installed physical platform has the parent-link
orientation used by the delivery lists. -/
theorem physical_bond_sLink (a b : Move) (e : Direction 3)
    (hp : nbr a.1 e=b.1)
    (hb : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw a.2 b.2 e) :
        SLink a b := by
  exact Tile.Construction.Passes.Delay.StationParents.bondChain_serial [a,b] ⟨⟨e,hp,hb⟩,trivial⟩ 0
      (by simp)

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

/-- The original repaired deposit source ends at its actual final fresh tile. -/
theorem delayNew_last (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
    (placed f ((SourcePiece.delayNew run h).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length
        (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
              (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
            (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)))),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
            (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
  dsimp only
  have hn : 0 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)
    simp only [hr,List.length_cons]
    omega
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  rw [finRange_last hn]
  rfl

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

/-- The original live-key selection chooses this same actual route; its
nonempty last move is therefore the last move of the whole pass. -/
theorem travel_pass_last (w : WordVersion) (p : TParity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
      some (.live key)) (f : NativeFrame) (a : Move)
    (ha : (placed f ((SourcePiece.travelRoute w p mode key hk).moves f.turn)).getLast? = some a) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).getLast? = some a := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces]
  split
  · rename_i h
    have hkey : h.choose = key := by
      simpa only [Option.some.injEq,Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] using
        h.choose_spec.symm.trans hk
    have hroute : SourcePiece.travelRoute w p mode h.choose h.choose_spec =
        SourcePiece.travelRoute w p mode key hk := by
      cases hkey
      rfl
    rw [hroute]
    simp only [List.flatMap_append,List.flatMap_singleton,List.getLast?_append]
    rw [ha]
    rfl
  · rename_i h
    exact False.elim (h ⟨key,hk⟩)

/-- ORIGINAL scheduled At consumer. The live key and positive successor
word length are *derived*, not premises. The output is the actual handoff
target and the full original flattened next pass with endpoint implications
and nonempty endpoints. -/
theorem travel_at_actual_next_seam
    {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat}
    (w : WordVersion) (p : TParity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.travel p mode⟩ f) :
    ∃ (key : Key)
      (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits) = some (.live key)),
      let route := SourcePiece.travelRoute w p mode key hk
      let w' := w.write route.output
      let f' := f.shift (pos 0 17 0)
      let ctx := actualNextCtx w' p key f'
      route.handoff f = some (.outgoing ctx f') ∧
        (∃ a, ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
            fun Q => placed f (Q.moves f.turn)).getLast? = some a) ∧
        (∃ b, ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b) ∧
        Tile.Construction.Passes.Fup.Links.Seam
          ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
            fun Q => placed f (Q.moves f.turn))
          ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
            fun Q => placed f' (Q.moves f'.turn)) := by
  obtain ⟨key, hk⟩ :=
    Tile.Construction.Arm.Parents.travel_at_live w p mode hcb hA
  have hL : 0 < w.bits.length := by
    have hn := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hn
    omega
  obtain ⟨hhand,⟨a,ha⟩,hhead,hseam⟩ :=
    travel_next_seam_fixed w p mode key hk f hL
  have hwhole := travel_pass_last w p mode key hk f a ha
  refine ⟨key,hk,hhand,⟨a,hwhole⟩,hhead,?_⟩
  intro a' b' hlast hfirst
  rw [hwhole] at hlast
  cases hlast
  exact hseam a b' ha hfirst

end

end Tile.Construction.Travel.HandoffSeams



end

-- source: Tile.Construction.Passes.Lift.CopyHandoffSeams
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Lift.CopyHandoffSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zp zm)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion plainTile)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Fup.Links (Seam)

/-- The target frame is the original source's north+17, z+7 translation,
    retaining its quarter turn. -/
theorem lift_shift_place (f : NativeFrame) :
    (f.shift (pos 0 17 7)).place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)) =
      f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext d
  fin_cases d <;> rfl

/-- Move the checked native edge into actual framed, fully rendered positions. -/
theorem lift_shift_link (f : NativeFrame)
    (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (t : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),t)) :
    SLink
      (f.place a.1, plainTile f.turn a.2)
      ((f.shift (pos 0 17 7)).place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),
       plainTile (f.shift (pos 0 17 7)).turn t) := by
  have hs := Tile.Construction.Arm.Parents.native_bond_link f h
  rw [← lift_shift_place f] at hs
  simpa only [NativeFrame.shift] using hs

/-- Extract the exact source last element, preserving its full native tile. -/
theorem lift1_placed_last (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key)
    (f : NativeFrame) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).getLast? = some a) :
    (placed f ((SourcePiece.lift1 w p key live).moves f.turn)).getLast? =
      some (f.place a.1, plainTile f.turn a.2) := by
  simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,ha,
    Option.map_some]
  rfl

/-- The COMPLETE first actual COPY move, not the reference LU stand-in. -/
theorem copy_placed_head (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Fin 2) (mu : Bool) (f : NativeFrame)
    (hw : w.bits ≠ []) :
    (placed f ((SourcePiece.copy w p j mu).moves f.turn)).head? =
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),
            plainTile f.turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p j mu)) := by
  cases hb : w.bits with
  | nil => exact False.elim (hw hb)
  | cons b rest =>
    have hhead := Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head p j mu b rest
    simp only [SourcePiece.moves,placed,List.map_map,List.head?_map,hb,hhead,Option.map_some]
    rfl

/-- The word handed to COPY0 is nonempty, by the ORIGINAL LIFT engine. -/
theorem lift_output_ne_nil (w : WordVersion) (hw : w.bits ≠ []) :
    (w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)).bits ≠
        [] := by
  have hlen := Tile.Construction.Passes.Delay.Generation.output_length
    Tile.Construction.Passes.Out.OutgoingSource.Engine.lift1 w.bits
  have hpos : 0 < w.bits.length := List.length_pos_of_ne_nil hw
  intro hzero
  change Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits = [] at hzero
  rw [hzero] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The exact LIFT1 original piece joins the copy piece constructed by its
    actual SourcePiece.handoff, including the rotated +7 translated frame. -/
theorem lift1_to_copy0_piece
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    let u := SourcePiece.lift1 w p key live
    let w' := w.write u.output
    let mu : Bool := decide (key = .T)
    let f' := f.shift (pos 0 17 7)
    Seam (placed f (u.moves f.turn))
         (placed f' ((SourcePiece.copy w' p.flip 0 mu).moves f'.turn)) := by
  dsimp only
  let w' := w.write
    (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)
  let mu : Bool := decide (key = .T)
  let f' := f.shift (pos 0 17 7)
  have hw' : w'.bits ≠ [] := lift_output_ne_nil w hw
  have hhead := copy_placed_head w' p.flip 0 mu f' hw'
  have hkey : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p
          Tile.Construction.Passes.Lift.Lft1Control.initial 0 w.bits).2 =
      some key := by
    rw [Tile.Construction.Arm.Parents.lift_stationRun_state]
    exact live
  intro x y hx hy
  simp only [SourcePiece.output] at hy
  rw [hhead] at hy
  cases hy
  cases he : (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).getLast? with
  | none =>
      simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,
        he,Option.map_none] at hx
      cases hx
  | some a =>
      rw [lift1_placed_last w p key live f a he] at hx
      cases hx
      exact lift_shift_link f a (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0 mu)
        (Tile.Construction.Passes.Lift.PaintLiftPass.lift1_lift2_bond
          p key w.bits hw hkey a he)

/-- COPY0's output copies its word: this is the source handoff's actual
    complete next word, with no reselected key and no header premise. -/
theorem copy0_to_copy1_piece
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let u := SourcePiece.copy w p 0 mu
    let w' := w.write u.output
    let f' := f.shift (pos 0 17 7)
    Seam (placed f (u.moves f.turn))
         (placed f' ((SourcePiece.copy w' p.flip 1 mu).moves f'.turn)) := by
  dsimp only
  let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits)
  let f' := f.shift (pos 0 17 7)
  have houtput :
      Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits = w.bits :=
    Tile.Construction.Passes.Out.OutgoingEnvelope.copy_output 0 w.bits
  have hw' : w'.bits ≠ [] := by
    simpa [w',WordVersion.write,houtput] using hw
  have hhead := copy_placed_head w' p.flip 1 mu f' hw'
  intro x y hx hy
  simp only [SourcePiece.output] at hy
  rw [hhead] at hy
  cases hy
  cases he : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 0 mu w.bits).getLast? with
  | none =>
      simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,
        he,Option.map_none] at hx
      cases hx
  | some a =>
      have hx' :
          (placed f ((SourcePiece.copy w p 0 mu).moves f.turn)).getLast? =
            some (f.place a.1,plainTile f.turn a.2) := by
        simp only [SourcePiece.moves,placed,List.map_map,
          List.getLast?_map,he,Option.map_some]
        rfl
      rw [hx'] at hx
      cases hx
      exact lift_shift_link f a (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mu)
        (Tile.Construction.Passes.Lift.PaintLiftCopy.lift2_lift3_bond p mu w.bits hw a he)

/-- Actual COPY0 passPieces → its actual passNext's COPY1 passPieces.
    Both lists are singleton pieces, so the transfer needs no invented
    recipient tile or auxiliary source schedule. -/
theorem copy0_copy1_passPieces
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w,.copy p 0 mu⟩
    let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits)
    let ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w',.copy p.flip 1 mu⟩
    let f' := f.shift (pos 0 17 7)
    Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing ctx' f') ∧
    Seam
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        (fun P => placed f (P.moves f.turn)))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        (fun P => placed f' (P.moves f'.turn))) := by
  dsimp only
  constructor
  · rfl
  · simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton,SourcePiece.output]
      using
      copy0_to_copy1_piece w p mu f hw

/-- The original dependent source constructor preserves its precise key,
word write and translated frame in both native key branches. -/
theorem lift1_handoff (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
          (f : NativeFrame) :
    (SourcePiece.lift1 w p key live).handoff f=some
      (Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing
        ⟨w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits),
          .copy p.flip 0 (decide (key=.T))⟩ (f.shift (pos 0 17 7))) := by
  cases key <;> rfl

/-- Actual productive LIFT1 passPieces → passNext's first COPY0.
    The existential is the existing productive source branch certificate
    (under At it comes from W3, not from a newly asserted seam/port). -/
theorem lift1_copy0_passPieces
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (f : NativeFrame) (hw : w.bits ≠ [])
    (hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key) :
    let key := Classical.choose hex
    let mu : Bool := decide (key = .T)
    let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)
    let ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w,.lift1 p⟩
    let ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w',.copy p.flip 0 mu⟩
    let f' := f.shift (pos 0 17 7)
    Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing ctx' f') ∧
    Seam
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        (fun P => placed f (P.moves f.turn)))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        (fun P => placed f' (P.moves f'.turn))) := by
  classical
  dsimp only
  let key := Classical.choose hex
  have hkey := Classical.choose_spec hex
  let mu : Bool := decide (key = .T)
  have hs := lift1_to_copy0_piece w p key hkey f hw
  have hpass :
      Tile.Construction.Arm.Passes.liftPieces w p = [SourcePiece.lift1 w p key hkey] := by
    unfold Tile.Construction.Arm.Passes.liftPieces
    rw [dif_pos hex]
  constructor
  · unfold Tile.Construction.Arm.Passes.passNext
    rw [Tile.Construction.Arm.Passes.passPieces, hpass]
    simp only [List.getLast?_singleton,Option.bind_some,lift1_handoff] <;> rfl
  · rw [Tile.Construction.Arm.Passes.passPieces, hpass]
    simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton,SourcePiece.output]
      using hs

/-- The original scheduled LIFT branch already has a final route key.
The existing actual pass-last producer rules out its empty-key branch. -/
theorem lift1_key_of_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.lift1 p⟩ f) :
    ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key := by
  classical
  have hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx=.out →
      Tile.Construction.Arm.Passes.OutLive ⟨w,.lift1 p⟩ := by
    intro hseg side odd hk
    cases hk
  obtain ⟨P,hP,-⟩ := Tile.Construction.Arm.Passes.pass_last hcb hA hout
  by_contra he
  have hp : Tile.Construction.Arm.Passes.liftPieces w p=[] := by
    simp only [Tile.Construction.Arm.Passes.liftPieces,dif_neg he]
  simp only [Tile.Construction.Arm.Passes.passPieces,hp,List.getLast?_nil] at hP
  cases hP

/-- LIFT's actual scheduled handoff meets the complete COPY0 pass.
The original At producer supplies word nonemptiness and the existing live key. -/
theorem lift1_copy0_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.lift1 p⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.lift1 p⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.lift1 p⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have he := lift1_key_of_at w p f hcb hA
  have hc := lift1_copy0_passPieces w p f (Tile.Construction.Arm.Parents.at_bits_nonempty hA) he
  have hn := hc.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact hc.2

/-- COPY0's actual scheduled handoff meets the complete COPY1 pass,
with the original copied output word and source frame shift. -/
theorem copy0_copy1_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.copy p 0 mu⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 0 mu⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 0 mu⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have hc := copy0_copy1_passPieces w p mu f (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
  have hn := hc.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact hc.2

end Tile.Construction.Passes.Lift.CopyHandoffSeams

end



end

-- source: Tile.Construction.Passes.Delay.TravelSeam
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.TravelSeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

/-- The source final generation is the only admissible final deposit. -/
theorem at_final_key
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j)
    {ph : Nat} {bit first : Bool}
    (hk : run.key = .deposit ph bit first true) :
    run.generation = Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits ∧
    ph = run.generation % 32 ∧ bit = true ∧ first = false ∧
    frame = run.frame ∧
    2 ≤ run.original.bits.length := by
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨r,hctx,hframe,_,_,_,hword,hbound⟩ := hcl
  have hr : r = run := by
    have hkind := congrArg RunContext.kind hctx
    simpa only [RunContext.kind,RunKind.delay.injEq] using hkind.symm
  subst r
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hword]
    exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  have hG : run.generation =
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hbound with hlt | heq
    · obtain ⟨phase,hcase⟩ :=
        (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
      rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hcase
      rcases hcase with h | ⟨b,f,h⟩ <;> cases h
    · exact heq
  have hkEnd := Tile.Construction.Passes.Delay.Generation.key_last run hstop hG
  rw [hk] at hkEnd
  have hparts : ph = Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits %
      32 ∧
      bit = true ∧ first = false := by
    simpa only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq, and_true] using hkEnd
  rcases hparts with ⟨hphase,hbit,hfirst⟩
  exact ⟨hG, by rw [hG]; exact hphase, hbit, hfirst,
    hframe, hstop.2⟩

/-- Scheduled phase arithmetic. No arbitrary word table or source census. -/
theorem scheduled_gate_y (L g ph : Nat)
    (hL : 2 ≤ L)
    (hg : g = Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1))
    (hph : ph = g % 32) :
    (17 : Int) * (g : Int) +
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph + 4 =
        32 * (L : Int) - 11 := by
  have hq : (17 * g + 15) / 32 = L - 1 := by
    change Tile.Construction.Passes.Delay.Word.outsBefore g = L-1
    rw [hg]
    exact Tile.Construction.Passes.Delay.Word.outsBefore_phasePass (L-1)
  have hOut : Tile.Construction.Passes.Delay.Word.isOutPhase (g % 32) = true := by
    apply (Tile.Construction.Passes.Delay.Word.output_iff g).mp
    rw [hg, Tile.Construction.Passes.Delay.Word.outsBefore_phasePass]
  have hPhase :
      Tile.Construction.Passes.Delay.Control.outputPhase
        (⟨g % 32, Nat.mod_lt g (by omega)⟩ : Fin 32) = true := by
    have hh : g % 32 < 32 := Nat.mod_lt g (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hh] at hOut
    exact hOut
  have hOffset :=
    Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
      (⟨g % 32, Nat.mod_lt g (by omega)⟩ : Fin 32) hPhase
  have hRem : (17 * g) % 32 ≤ 16 := by
    have hmod : (17 * (g % 32)) % 32 = (17 * g) % 32 := by
      simp [Nat.mul_mod]
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at hOffset
    rw [hmod] at hOffset
    omega
  have hDiv := Nat.mod_add_div (17*g) 32
  have hDiv15 := Nat.mod_add_div (17*g+15) 32
  have hNat : 17*g = 32*(L-1) + (17*g)%32 := by omega
  have hCast := congrArg (fun k : Nat => (k : Int)) hNat
  have hRemMod : (17*ph)%32 = (17*g)%32 := by
    rw [hph]
    simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset, hRemMod]
  have hsub : (L - 1 : Nat) + 1 = L := by omega
  have hsubInt : ((L - 1 : Nat) : Int) = (L : Int) - 1 :=
    Nat.cast_sub (by omega)
  push_cast at hCast
  rw [hsubInt] at hCast
  omega

/-- Lattice calculation of the actual rotated recipient frame. -/
theorem scheduled_neighbor (run : DelayRun)
    (ph : Nat)
    (hL : 2 ≤ run.original.bits.length)
    (hg : run.generation =
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits)
    (hph : ph = run.generation % 32) :
    nbr
      (run.frame.place
        (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
            (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)))
              zp =
      run.turnedFrame.place (pos (-1) 1 1) := by
  have hLen : run.word.bits.length = run.original.bits.length := by
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
      run.original.bits.length
    exact Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hY := scheduled_gate_y run.original.bits.length run.generation ph
    hL (by simpa [Tile.Construction.Passes.Delay.Generation.lastGeneration] using hg) hph
  have hc : run.word.bits.length - 1 < run.word.bits.length := by omega
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  rw [hLen]
  rcases run with ⟨original, ⟨origin, turn⟩, mode, parity, generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.frame,DelayRun.turnedFrame,NativeFrame.place,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate, pos, nbr, zp,Direction.step,
      AxisSign.coefficient,Pi.single_apply,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two] at * <;> omega

/-- The literal first TRAVEL station of the handoff target is the initial LU. -/
theorem actual_travel_first
    (run : DelayRun) (ph : Nat)
    (hL : 0 < run.original.bits.length) :
    let w := run.word.write run.original.bits
    let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
    let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
    let F := run.turnedFrame
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mu⟩).flatMap
        (fun P => placed F (P.moves F.turn))).head? =
      some (F.place (pos (-1) 1 1),
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn run.mode p) := by
  dsimp only
  let w := run.word.write run.original.bits
  let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
  let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
  let F := run.turnedFrame
  have hwlen : 0 < w.bits.length := by simpa [w,WordVersion.write] using hL
  have hh := Tile.Construction.Arm.Parents.travelStation_head w p mu
    (⟨0,hwlen⟩ : Fin w.bits.length) F
  have hh' : (placed F
      ((SourcePiece.travelStation w p mu (⟨0,hwlen⟩ : Fin w.bits.length)).moves
        F.turn)).head? =
      some (F.place (pos (-1) 1 1),
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn run.mode p) := by
    rw [hh]
    have hcol :
        Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length 0 = pos 0 0 0 := by
      simpa [pos] using
        (Tile.Construction.Dispatch.Cube.columnOrigin_coords w.bits.length 0 hwlen)
    rw [hcol]
    have hc :
        Engine.stateAt (.travel mu) w.bits 0 =
          Tile.Construction.Travel.TrvControl.initial mu := rfl
    rw [hc, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    simp [Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU,
      Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU,
          Tile.Construction.Travel.TrvReader.readerTile,
      NativeFrame.place, Position.translate, pos, mu]
  have hblocks := Tile.Construction.Passes.Fup.Links.head?_flatMap hwlen
    (fun c : Fin w.bits.length =>
      placed F ((SourcePiece.travelStation w p mu c).moves F.turn)) hh'
  simpa only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces,
    List.flatMap_append,List.flatMap_map] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hblocks

/-- The full final generation ends at the actual repaired-deposit tile. -/
theorem actual_delay_last
    (run : DelayRun) (ph : Nat)
    (hk : run.key = .deposit ph true false true)
    (frame : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run
      ⟨ph,true,false,true,hk⟩
    ((Tile.Construction.Arm.Passes.delayPieces run).flatMap
      (fun P => placed frame (P.moves frame.turn))).getLast? =
      some
        (frame.place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
            (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)),
         Tile.Construction.Passes.Delay.DepositRepairStock.newTile a frame.turn
           (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
  dsimp only
  let dep : ∃ phase bit first fin, run.key = .deposit phase bit first fin :=
    ⟨ph,true,false,true,hk⟩
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep
  have hfinal : Tile.Construction.Arm.Passes.delayEnd run = [.delayNew run dep] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    rename_i ph' hcase
    have hbad := hk.symm.trans hcase
    cases hbad
  have hgeom : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
      (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) := by
    exact (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hk).1
  have hl := Tile.Construction.Arm.Parents.delayNew_last run dep frame
  dsimp only at hl
  rw [hgeom] at hl
  simp only [Tile.Construction.Arm.Passes.delayPieces,hfinal,List.flatMap_append,
    List.flatMap_map,List.flatMap_singleton,
    List.getLast?_append,Option.some_or] 
  rw [hl]
  rfl

/-- Scheduled original handoff: the exact last DELAY tile positively bonds
    to the exact first TRAVEL tile of its original outgoing passPieces. -/
theorem scheduled_delay_travel_seam_of_leg
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j)
    (ph : Nat) (bit first : Bool)
    (hkey : run.key = .deposit ph bit first true) :
    let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hkey⟩
    let next := P.handoff frame
    ∃ (ctx : RunContext) (f' : NativeFrame),
      next = some (.outgoing ctx f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
          (fun P => placed frame (P.moves frame.turn)))
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          (fun Q => placed f' (Q.moves f'.turn))) := by
  obtain ⟨hg,hph,hb,hfirst,hframe,hL⟩ :=
    at_final_key run frame hA hseg hkey
  subst bit
  subst first
  subst frame
  let dep : ∃ phase bit first fin, run.key = .deposit phase bit first fin :=
    ⟨ph,true,false,true,hkey⟩
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep
  let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
  let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
  let w := run.word.write run.original.bits
  let F := run.turnedFrame
  have hhand :
      (SourcePiece.delayNew run dep).handoff run.frame =
        some (.outgoing ⟨w,.travel p mu⟩ F) := by
    simp [SourcePiece.handoff, hkey,w,p,mu,F]
  refine ⟨⟨w,.travel p mu⟩,F,hhand,?_⟩
  have hend := actual_delay_last run ph hkey run.frame
  have hstart := actual_travel_first run ph (by omega)
  have hp : nbr
      (run.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
          (run.word.bits.length-1))
        (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)))
            zp =
      F.place (pos (-1) 1 1) :=
    scheduled_neighbor run ph hL hg hph
  have hturn : F.turn = (1 : Fin 4) + run.frame.turn := by
    simp [F,DelayRun.turnedFrame,DelayRun.frame]
  have hstrength := (Tile.Construction.Passes.Delay.DepositRepairContacts.final_contact
      a run.frame.turn ph true false hkey).2.2
  rw [← hturn] at hstrength
  intro x y hx hy
  simp only [Tile.Construction.Arm.Passes.passPieces] at hx
  rw [hend] at hx
  rw [hstart] at hy
  cases hx
  cases hy
  apply Tile.Construction.Arm.Parents.physical_bond_sLink _ _ zp hp
  have hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Delay.DepositRepairStock.newTile a run.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a))
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn a.1
        (Tile.Construction.Passes.Delay.Control.uniformLaunch a.2.1 ph)) zp := by omega
  simpa only [p,mu,w,F,a,depositParams] using hpositive

/-- The original At clause itself identifies a DELAY leg. -/
theorem at_delay_leg {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame) :
    ∃ j, Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j := by
  have hcl := hA.2.2.2.2
  have hk : (⟨run.word,.delay run⟩ : RunContext).kind = .delay run := rfl
  cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j => exact ⟨j,rfl⟩
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hk; cases hk

/-- The original scheduled final DELAY generation bonds to the exact first
full tile of its own outgoing TRAVEL continuation. -/
theorem scheduled_delay_travel_seam
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (ph : Nat) (bit first : Bool)
    (hkey : run.key = .deposit ph bit first true) :
    let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hkey⟩
    ∃ (ctx : RunContext) (f' : NativeFrame),
      P.handoff frame = some (.outgoing ctx f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
          (fun P => placed frame (P.moves frame.turn)))
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          (fun Q => placed f' (Q.moves f'.turn))) := by
  obtain ⟨j,hseg⟩ := at_delay_leg run frame hA
  exact scheduled_delay_travel_seam_of_leg run frame hA hseg ph bit first hkey

end Tile.Construction.Passes.Delay.TravelSeam



end

end

-- source: Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame SourcePiece RunContext Engine plainTile delayTile)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

noncomputable section

/-- This is a fixed 51-point HEAD geometry fact, not an enumeration of
states/stock/routes. The final head tile is outside shear indices 11 and 12.
It has one original outgoing port, `.launch`, on zp. -/
theorem fixed_gate_port :
    Tile.Construction.Passes.Tdn.RouteJ.roleTileL
      (.base (.head Tile.Construction.Native.KeyData.gateIdx)) zp = some .launch := by
  change (Tile.Construction.Passes.Tdn.RouteJ.headTileL Tile.Construction.Native.KeyData.gateIdx)
      zp = some .launch
  have hlast :
      ¬ Tile.Construction.Native.KeyData.gateIdx.val + 1 <
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length := by
    rw [Tile.Construction.Native.KeyData.gateIdx_val]
    decide
  have hdir :
      zp ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Lift.Lft1Route.point
          (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0)
          Tile.Construction.Native.KeyData.gateIdx)
        (Tile.Construction.Passes.Lift.Lft1Route.prior
          (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0)
          (-1,8,5) Tile.Construction.Native.KeyData.gateIdx) := by
    decide
  simp [Tile.Construction.Passes.Tdn.RouteJ.headTileL,
      Tile.Construction.Passes.Lift.Lift1RouteJ.serialTileR,
    hlast, hdir]

/-- The source routeBody endpoint for an arbitrary ORIGINAL spelling M.
The whole emitting route remains unchanged; no stand-in is emitted. -/
theorem routeBody_last
    (M : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) (j : Fin 4) :
    (((Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile M) n).map
      fun m => (m.1, plainTile j m.2))).getLast? =
    some (pos (-1) 18 (-7),
      plainTile j (GlueLift.liftTile M
        (Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
            (.head Tile.Construction.Native.KeyData.gateIdx))))) := by
  obtain ⟨en, hen, hc, ht⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  have hraw :
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile M) n).getLast? =
        some (pos (-1) 18 (-7), GlueLift.liftTile M en.t) := by
    simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
    rw [Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
      (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
        (by rw [List.getLast?_map, hen]; rfl))]
    simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
    rfl
  rw [List.getLast?_map, hraw]
  simp only [Option.map_some, ht]

/-- Original emitted TDN and TDM route last full moves, both at same
negative-shear endpoint and each with its own source spelling. -/
theorem tdn_last (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) :
    (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
          (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
            (.base (.head Tile.Construction.Native.KeyData.gateIdx))))) := by
  simp only [placed, List.getLast?_map]
  change Option.map (fun m => (f.place m.1, m.2))
    (((Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile _) w.bits.length).map
      fun m => (m.1, plainTile f.turn m.2)).getLast?) = _
  rw [routeBody_last]
  rfl

theorem tdm_last (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmRoute w j mu p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile
          (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
          (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
            (.base (.head Tile.Construction.Native.KeyData.gateIdx))))) := by
  simp only [placed, List.getLast?_map]
  change Option.map (fun m => (f.place m.1, m.2))
    (((Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile _) w.bits.length).map
      fun m => (m.1, plainTile f.turn m.2)).getLast?) = _
  rw [routeBody_last]
  rfl

/-- These exact route endpoints carry the original launch spelling. -/
theorem tdn_gate_zp (j : Fin 12) (p : Bool) :
    (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
        (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) zp =
      some (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  change ((Tile.Construction.Passes.Tdn.RouteJ.roleTileL
    (.base (.head Tile.Construction.Native.KeyData.gateIdx))) zp).map
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p) = _
  rw [fixed_gate_port]
  rfl

theorem tdm_gate_zp (j : Fin 3) (mu p : Bool) :
    (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
        (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) zp =
      some (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p) := by
  change ((Tile.Construction.Passes.Tdn.RouteJ.roleTileL
    (.base (.head Tile.Construction.Native.KeyData.gateIdx))) zp).map
      (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p) = _
  rw [fixed_gate_port]
  rfl

/-- For a literal source pass consisting of all stations and the final
route, the route is the last piece, even when earlier pieces are empty. -/
theorem last_piece_tdn (w : WordVersion) (j : Fin 12) (p : Bool) :
    (Tile.Construction.Arm.Passes.passPieces ⟨w, .tdn j p⟩).getLast? =
      some (.tdnRoute w j p) := by
  simp [Tile.Construction.Arm.Passes.passPieces, List.getLast?_append]

theorem last_piece_tdm (w : WordVersion) (j : Fin 3) (mu p : Bool) :
    (Tile.Construction.Arm.Passes.passPieces ⟨w, .tdm j mu p⟩).getLast? =
      some (.tdmRoute w j mu p) := by
  simp [Tile.Construction.Arm.Passes.passPieces, List.getLast?_append]

/-- Exact last block of a flattened list; copying the small generic adapter
used in ArmHeadSeam because it was intentionally declared private there. -/
theorem last_flatMap {α β : Type} (xs : List α) (F : α → List β)
    (a : α) (b : β) (ha : xs.getLast? = some a)
    (hb : (F a).getLast? = some b) :
    (xs.flatMap F).getLast? = some b := by
  have hn : xs ≠ [] := by
    intro hz
    simp [hz] at ha
  have hg : xs.getLast hn = a := by
    rw [List.getLast?_eq_some_getLast hn] at ha
    exact Option.some.inj ha
  have hs : xs.dropLast ++ [a] = xs := by
    simpa only [hg] using List.dropLast_concat_getLast hn
  rw [← hs, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getLast?_append, hb, Option.some_or]

theorem tdn_flat_last (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      fun P => placed f (P.moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
          (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
            (.base (.head Tile.Construction.Native.KeyData.gateIdx))))) :=
  last_flatMap _ _ _ _ (last_piece_tdn w j p) (tdn_last w j p f)

theorem tdm_flat_last (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mu p⟩).flatMap
      fun P => placed f (P.moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile
          (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
          (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
            (.base (.head Tile.Construction.Native.KeyData.gateIdx))))) :=
  last_flatMap _ _ _ _ (last_piece_tdm w j mu p) (tdm_last w j mu p f)

/-- The first full original TDN station, not the reference LU or a
separate replacement model. Uses the existing station_head theorem and
the checked finite-range head adapter. -/
theorem next_tdn_head (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
              j p
            (w.bits[0]'hL)) (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have hh := Tile.Construction.Arm.Parents.tdnStation_head w j p
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hc := Tile.Construction.Dispatch.Cube.columnOrigin_coords
    w.bits.length 0 hL
  have hh' :
      (placed f ((SourcePiece.tdnStation w j p
        (⟨0,hL⟩ : Fin w.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdn.StructJ.spellN j p (w.bits[0]'hL))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
    simpa only [Tile.Construction.Travel.HandoffSeams.column_origin_first,
      Position.translate, zero_add] using hh
  have hfirst := Tile.Construction.Passes.Fup.Links.head?_flatMap hL
    (fun c : Fin w.bits.length =>
      placed f ((SourcePiece.tdnStation w j p c).moves f.turn)) hh'
  simpa only [Tile.Construction.Arm.Passes.passPieces, List.flatMap_append,
    List.flatMap_map, List.flatMap_singleton] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hfirst

/-- This is the ACTUAL mode-scoped TDM first reader after both north17
and negative shears, via the checked full-source identity in ArmParents. -/
theorem next_tdm_head (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mu p⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        plainTile f.turn (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p (w.bits[0]'hL))
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have hh := Tile.Construction.Arm.Parents.tdmStation_head w j mu p
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hc := Tile.Construction.Dispatch.Cube.columnOrigin_coords w.bits.length 0 hL
  have hh' :
      (placed f ((SourcePiece.tdmStation w j mu p
        (⟨0,hL⟩ : Fin w.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p (w.bits[0]'hL))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
    simpa only [Tile.Construction.Travel.HandoffSeams.column_origin_first,
      Position.translate, zero_add] using hh
  have hfirst := Tile.Construction.Passes.Fup.Links.head?_flatMap hL
    (fun c : Fin w.bits.length =>
      placed f ((SourcePiece.tdmStation w j mu p c).moves f.turn)) hh'
  simpa only [Tile.Construction.Arm.Passes.passPieces, List.flatMap_append,
    List.flatMap_map, List.flatMap_singleton] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hfirst

/-- DELAY at generation zero does not change the output word. It changes
the renderer: the next *complete* first tile is delayTile, not plainTile. -/
theorem next_delay_head (w : WordVersion) (f : NativeFrame)
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (hL : 0 < w.bits.length) :
    let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun := ⟨w,f,mu,p,0⟩
    ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile mu p
          Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
  dsimp only
  let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun := ⟨w,f,mu,p,0⟩
  have hr : run.word.bits = w.bits := rfl
  have hs : run.initial = Tile.Construction.Passes.Delay.Control.initial := rfl
  have hn : 0 < run.word.bits.length := by simpa [hr] using hL
  have hh := Tile.Construction.Arm.Parents.delayStation_head run
    (⟨0,hn⟩ : Fin run.word.bits.length) f
  have hc := Tile.Construction.Dispatch.Cube.columnOrigin_coords
    run.word.bits.length 0 hn
  have hh' :
      (placed f ((SourcePiece.delayStation run
        (⟨0,hn⟩ : Fin run.word.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile mu p
            Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
    have hzero : Engine.stateAt (.delay run.initial) w.bits 0 =
        Tile.Construction.Passes.Delay.Control.initial := rfl
    have hm : run.mode = mu := rfl
    have hp : run.parity = p := rfl
    simpa only [Tile.Construction.Travel.HandoffSeams.column_origin_first,hr,hzero,hm,hp,
      Position.translate,zero_add] using hh
  have hfirst := Tile.Construction.Passes.Fup.Links.head?_flatMap hn
    (fun c : Fin run.word.bits.length =>
      placed f ((SourcePiece.delayStation run c).moves f.turn)) hh'
  change ((Tile.Construction.Arm.Passes.delayPieces run).flatMap
    fun P => placed f (P.moves f.turn)).head? = _
  simpa only [Tile.Construction.Arm.Passes.delayPieces, List.flatMap_append,
    List.flatMap_map] using Tile.Construction.Passes.Fup.Links.head?_append_of hfirst

/-- First and last endpoint coordinates are adjacent in the real shifted
frame. The turn fixes ±z, so the child receives its parent on zm. -/
theorem shear_neighbor (f : NativeFrame) :
    Position.translate zm.step
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1)) =
      f.place (pos (-1) 18 (-7)) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  have hz : Tile.Construction.Family.OwnedFrame.turnJ f.turn zm = zm := by
    exact Tile.Construction.Travel.HandoffSeams.turn_zm f.turn
  have hpos : nbr (pos (-1) 18 (-6)) zm = pos (-1) 18 (-7) := by
    funext a
    fin_cases a <;> simp [nbr,pos,zm,Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have hsum : pos 0 17 (-7) + pos (-1) 1 1 = pos (-1) 18 (-6) := by
    funext a; fin_cases a <;> simp [pos]
  rw [hsum]
  have hs := Tile.Construction.Intake.DeliveryLinks.place_step f (pos (-1) 18 (-6)) zm
  rw [hz] at hs
  rw [← hs]
  exact congrArg f.place hpos

/-- The one positive launch face between full installed tiles.
The source gate is not substituted for the reader. -/
theorem link_plain (f : NativeFrame) (g : String)
    (gate reader : PhysicalTile 3 String)
    (hg : gate zp = some g) (hr : reader zm = some g) :
    SLink
      (f.place (pos (-1) 18 (-7)), plainTile f.turn gate)
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1),
        plainTile f.turn reader) := by
  have hz : Tile.Construction.Family.OwnedFrame.turnJ f.turn zm = zm := by
    exact Tile.Construction.Travel.HandoffSeams.turn_zm f.turn
  have hp : Tile.Construction.Family.OwnedFrame.turnJ f.turn zp = zp := by
    exact Tile.Construction.Travel.HandoffSeams.turn_zp f.turn
  have hsrc : (plainTile f.turn gate) zp =
      some (Tile.Construction.Frames.Frozen.label f.turn g) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,← hp,
      Tile.Construction.Family.OwnedFrame.tile_face,hg]
    rfl
  have hdst : (plainTile f.turn reader) zm =
      some (Tile.Construction.Frames.Frozen.label f.turn g) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,← hz,
      Tile.Construction.Family.OwnedFrame.tile_face,hr]
    rfl
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm (shear_neighbor f)
    (Tile.Construction.Frames.Frozen.label f.turn g) hdst
    (by simpa only [show zm.opposite = zp by decide] using hsrc)

/-- The DELAY reader has the source F0 north spelling (NOT .gate/@F1).
Only its incoming zm face is used. -/
theorem delay_north_face (f : NativeFrame)
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (b : Bool) :
    (delayTile f.turn
       (Tile.Construction.Passes.Delay.Reader.readerTile mu p
           Tile.Construction.Passes.Delay.Control.initial b .lu)) zm =
     some (Tile.Construction.Frames.Frozen.label f.turn
       (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
         (.lo p Tile.Construction.Passes.Delay.Control.initial 3))) := by
  change (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f.turn
    (Tile.Construction.Passes.Delay.Reader.readerTile mu p
        Tile.Construction.Passes.Delay.Control.initial b .lu)) zm = _
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir f.turn).symm zm =
      zm := by
    generalize f.turn = j
    fin_cases j <;> rfl
  rw [hz]
  simp only [Tile.Construction.Passes.Delay.Reader.readerTile, Option.map_some]
  change some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.north mu (.lo p Tile.Construction.Passes.Delay.Control.initial 3)) f.turn) = _
  congr 1
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p Tile.Construction.Passes.Delay.Control.initial 3),
        (0 : Fin 4)+f.turn) =
    Tile.Construction.Frames.Frozen.label f.turn
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p Tile.Construction.Passes.Delay.Control.initial 3))
  rw [zero_add,Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

theorem link_delay (f : NativeFrame) (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (gate : PhysicalTile 3 String) (b : Bool)
    (hg : gate zp = some
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p Tile.Construction.Passes.Delay.Control.initial 3))) :
    SLink
      (f.place (pos (-1) 18 (-7)),plainTile f.turn gate)
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1),
        delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile mu p
          Tile.Construction.Passes.Delay.Control.initial b .lu)) := by
  have hp : Tile.Construction.Family.OwnedFrame.turnJ f.turn zp = zp := by
    exact Tile.Construction.Travel.HandoffSeams.turn_zp f.turn
  have hsrc :
      (plainTile f.turn gate) zp =
        some (Tile.Construction.Frames.Frozen.label f.turn
          (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
            (.lo p Tile.Construction.Passes.Delay.Control.initial 3))) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,←hp,
      Tile.Construction.Family.OwnedFrame.tile_face,hg]
    rfl
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm (shear_neighbor f) _
    (delay_north_face f mu p b)
    (by simpa only [show zm.opposite = zp by decide] using hsrc)

/-- **PUBLIC TDN interpass seam, all j<11.** Both sides are the exact
fully flattened original passPieces, source passNext is the literal outgoing
target, source word is the original written output, and positivity follows
from the scheduled At. No future registration premise. -/
theorem scheduled_tdn_interpass
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Fin 11) (p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdn j.castSucc p⟩ f) :
    let piece := SourcePiece.tdnRoute w j.castSucc p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let ctx : RunContext := ⟨w',.tdn j.succ (!p)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.tdn j.castSucc p⟩ f =
       some (.outgoing ctx f') ∧
    Tile.Construction.Passes.Fup.Links.Seam
      ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j.castSucc p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let piece := SourcePiece.tdnRoute w j.castSucc p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let ctx : RunContext := ⟨w',.tdn j.succ (!p)⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdn j.castSucc) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have htarget :
      Tile.Construction.Arm.Passes.passNext ⟨w,.tdn j.castSucc p⟩ f =
        some (.outgoing ctx f') := by
    unfold Tile.Construction.Arm.Passes.passNext
    rw [last_piece_tdn]
    change (SourcePiece.tdnRoute w j.castSucc p).handoff f =
      some (.outgoing ctx f')
    have hj : j.castSucc.val < 11 := j.isLt
    simp only [SourcePiece.handoff, dif_pos hj]
    rfl
  have hbefore := tdn_flat_last w j.castSucc p f
  have hafter := next_tdn_head w' j.succ (!p) f' hL'
  have hlab :
      Tile.Construction.Passes.Tdn.Core.nextLaunch j.castSucc p =
        Tile.Construction.Passes.Tdn.Core.lo j.succ (!p) 3 :=
    Tile.Construction.Passes.Tdn.Core.nextLaunch_before_last j p
  have hsource :
      (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j.castSucc p)
        (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
          (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) zp =
      some (Tile.Construction.Passes.Tdn.Core.lo j.succ (!p) 3) := by
    rw [tdn_gate_zp, hlab]
  have hreader :
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
          j.succ (!p)
        (w'.bits[0]'hL')) (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) zm =
        some (Tile.Construction.Passes.Tdn.Core.lo j.succ (!p) 3) :=
    Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input j.succ (!p) _
  have hs := link_plain f (Tile.Construction.Passes.Tdn.Core.lo j.succ (!p) 3)
    _ _ hsource hreader
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  change SLink _ _
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

/-- **PUBLIC TDM0→1 and TDM1→2**, with the pass index encoded as Fin 2
rather than an extra future-pass premise. -/
theorem scheduled_tdm_interpass
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Fin 2) (mu p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm j.castSucc mu p⟩ f) :
    let piece := SourcePiece.tdmRoute w j.castSucc mu p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let ctx : RunContext := ⟨w',.tdm j.succ mu (!p)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.tdm j.castSucc mu p⟩ f =
      some (.outgoing ctx f') ∧
    Tile.Construction.Passes.Fup.Links.Seam
      ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j.castSucc mu p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let piece := SourcePiece.tdmRoute w j.castSucc mu p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let ctx : RunContext := ⟨w',.tdm j.succ mu (!p)⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdm j.castSucc) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have htarget :
      Tile.Construction.Arm.Passes.passNext ⟨w,.tdm j.castSucc mu p⟩ f =
        some (.outgoing ctx f') := by
    unfold Tile.Construction.Arm.Passes.passNext
    rw [last_piece_tdm]
    change (SourcePiece.tdmRoute w j.castSucc mu p).handoff f =
      some (.outgoing ctx f')
    have hj : j.castSucc.val < 2 := j.isLt
    simp only [SourcePiece.handoff, dif_pos hj]
    rfl
  have hbefore := tdm_flat_last w j.castSucc mu p f
  have hafter := next_tdm_head w' j.succ mu (!p) f' hL'
  have hlaunch :
      Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j.castSucc mu p =
        Tile.Construction.Passes.Tdm.North.lo j.succ mu (!p) 3 := by
    have hj : j.castSucc.val < 2 := j.isLt
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, dif_pos hj]
    rfl
  have hsource :
      (GlueLift.liftTile
        (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j.castSucc mu p)
        (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
          (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) zp =
      some (Tile.Construction.Passes.Tdm.North.lo j.succ mu (!p) 3) := by
    rw [tdm_gate_zp, hlaunch]
  have hreader :
      (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdm.StationParents.tdmSpell
        j.succ mu (!p) (w'.bits[0]'hL'))
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) zm =
      some (Tile.Construction.Passes.Tdm.North.lo j.succ mu (!p) 3) :=
    Tile.Construction.Arm.Parents.tdm_station_head_input j.succ mu (!p) _
  have hs := link_plain f (Tile.Construction.Passes.Tdm.North.lo j.succ mu (!p) 3)
    _ _ hsource hreader
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

/-- **PUBLIC TDM2→DELAY generation 0**. The target is a NEW original
DelayRun, whose word is the actual stageRow at generation zero. Its first
tile is really delayTile; no alternative or future-generation word. -/
theorem scheduled_tdm2_delay_seam
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (mu p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm ⟨2,by omega⟩ mu p⟩ f) :
    let piece := SourcePiece.tdmRoute w ⟨2,by omega⟩ mu p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
      ⟨w',f',Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu,
        Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),0⟩
    let ctx : RunContext := ⟨run.word,.delay run⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.tdm ⟨2,by omega⟩ mu p⟩ f =
      some (.outgoing ctx f') ∧
    Tile.Construction.Passes.Fup.Links.Seam
      ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm ⟨2,by omega⟩ mu p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let j : Fin 3 := ⟨2,by omega⟩
  let piece := SourcePiece.tdmRoute w j mu p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
    ⟨w',f',Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu,
      Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),0⟩
  let ctx : RunContext := ⟨run.word,.delay run⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdm j) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have hstage : run.word.bits =
      Tile.Construction.Passes.Delay.Word.stageRow w'.bits 0 := rfl
  have hstage0 : run.word.bits = w'.bits := rfl
  have htarget :
      Tile.Construction.Arm.Passes.passNext ⟨w,.tdm j mu p⟩ f =
        some (.outgoing ctx f') := by
    unfold Tile.Construction.Arm.Passes.passNext
    rw [last_piece_tdm]
    change (SourcePiece.tdmRoute w j mu p).handoff f =
      some (.outgoing ctx f')
    simp only [SourcePiece.handoff, dif_neg (show ¬ j.val < 2 from Nat.lt_irrefl 2)]
    rfl
  have hbefore := tdm_flat_last w j mu p f
  have hafter := next_delay_head w' f'
    (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
    (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p)) hL'
  have hlaunch :
      Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p =
        Tile.Construction.Passes.Delay.NorthSpelling.spell
          (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
          (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
            Tile.Construction.Passes.Delay.Control.initial 3) := by
    simp [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, j]
  have hsource :
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
        (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
          (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) zp =
        some (Tile.Construction.Passes.Delay.NorthSpelling.spell
          (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
          (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
            Tile.Construction.Passes.Delay.Control.initial 3)) := by
    rw [tdm_gate_zp,hlaunch]
  have hs := link_delay f
    (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
    (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
    (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
          (.head Tile.Construction.Native.KeyData.gateIdx))))
    (w'.bits[0]'hL') hsource
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

end

end Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams



end

-- source: Tile.Construction.Travel.CopyTravelSeam
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Travel.CopyTravelSeam

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zp zm)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Lift.PaintChain (Bonds BondChain)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

/-- The second copy pass already spells the real TRAVEL initial LO3. -/
theorem copy1_launch (p : Parity) (mode b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p.flip
      (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) b .lu zm =
      some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p (1 : Fin 2) mode) := by
  rfl

/-- The complete original COPY1 last tile bonds to the genuine next LU;
only the reference's nonblank receiving face is transferred. -/
theorem copy1_travel_bond (p : Parity) (mode : Bool)
    (bits : List Bool) (hw : bits ≠ []) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode bits).getLast? = some a)
    (b : Bool) :
    Bonds a (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
      Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) b .lu) := by
  let ex : Tile.Construction.Passes.Lift.PaintChain.SMove :=
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
      Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mode))
        Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR)
  have hlast := BondChain.last_bonds ex
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode bits) a
    (Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_chain p 1 mode bits hw) ha
  refine Tile.Construction.Passes.Lift.PaintChain.Bonds.replace_right hlast rfl ?_
  intro e l hl
  change Tile.Construction.Passes.Lift.Lift1J.relabel
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mode))
    Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR e = some l at hl
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst e
    rw [Option.some.injEq] at hl
    subst l
    exact copy1_launch p mode b
  · rw [if_neg he] at hl
    cases hl

theorem next_position (f : NativeFrame) :
    (f.shift (pos 0 17 7)).place (pos (-1) 1 1) =
      f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext d
  fin_cases d <;> rfl

/-- The literal second COPY piece joins its actual TRAVEL successor,
retaining the output word, parity flip, D/T mode and original frame. -/
theorem copy1_travel_piece (w : WordVersion) (p : Parity)
    (mode : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    P.handoff f = some (HandoffTarget.outgoing ctx' f') ∧
    Tile.Construction.Passes.Fup.Links.Seam (placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let P := SourcePiece.copy w p 1 mode
  let w' := w.write P.output
  let f' := f.shift (pos 0 17 7)
  have hlen : w'.bits.length = w.bits.length := by
    change (Engine.output (.copy 1) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL : 0 < w'.bits.length := by
    have hpos := List.length_pos_of_ne_nil hw
    omega
  have hhead := Tile.Construction.Travel.HandoffSeams.first_trv w' p
    (if mode then .T else .D) f' hL
  refine ⟨?_,?_⟩
  · rfl
  · intro x y hx hy
    rw [hhead] at hy
    cases hy
    cases he : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode w.bits).getLast? with
    | none =>
        simp only [P,SourcePiece.moves,placed,List.map_map,
          List.getLast?_map,he,Option.map_none] at hx
        cases hx
    | some a =>
        have hlast : (placed f (P.moves f.turn)).getLast? =
            some (f.place a.1,plainTile f.turn a.2) := by
          simp only [P,SourcePiece.moves,placed,List.map_map,
            List.getLast?_map,he,Option.map_some]
          rfl
        rw [hlast] at hx
        cases hx
        have hn := Tile.Construction.Arm.Parents.native_bond_link f
          (copy1_travel_bond p mode w.bits hw a he (w'.bits[0]'hL))
        rw [← next_position f] at hn
        exact hn

/-- Both original full pass lists, and the actual passNext of COPY1. -/
theorem copy1_travel_passPieces (w : WordVersion) (p : Parity)
    (mode : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  obtain ⟨hnext,hseam⟩ := copy1_travel_piece w p mode f hw
  constructor
  · simpa only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
      List.getLast?_singleton,Option.bind_some] using hnext
  · simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton] using hseam

/-- The original At supplies COPY1's word nonemptiness; the public
scheduled consumer requires no header, liveness or seam premise. -/
theorem copy1_travel_at {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (p : Parity) (mode : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.copy p 1 mode⟩
        f) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  exact copy1_travel_passPieces w p mode f (Tile.Construction.Arm.Parents.at_bits_nonempty hA)

end Tile.Construction.Travel.CopyTravelSeam



end

end

-- source: Tile.Construction.Passes.Out.LiftSeam
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftSeam

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zm)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece WordVersion OutExit plainTile)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

theorem keyed_placed_eq (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove) :
    Tile.Construction.Return.KeyedReturnLinks.placed f ms=placed f ms := rfl

theorem bterm_ne_nil (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame) :
    placed f ((SourcePiece.bterm w side odd ex).moves f.turn) ≠ [] := by
  rw [Tile.Construction.Arm.Parents.bterm_source]
  change Tile.Construction.Return.KeyedReturnLinks.placed f
      (Tile.Construction.Arm.Passes.toCbp ex).returnMoves ≠ []
  rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
  obtain ⟨rest,hr⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (w.bits.length-1)
  simp [hr]

/-- The actual rendered BTERM launch reaches the complete first reader
of any nonempty productive LIFT word at the source's exact shifted frame. -/
theorem bterm_lift_pass_seam (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (v : WordVersion)
    (hw : v.bits ≠ [])
    (hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 v.bits)=some key) :
    let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
    let f' := f.shift (pos 0 17 0)
    Seam (placed f ((SourcePiece.bterm w side odd ex).moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ⟨v,.lift1 p⟩).flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  classical
  dsimp only
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  let f' := f.shift (pos 0 17 0)
  let key := hex.choose
  have hp : Tile.Construction.Arm.Passes.liftPieces v
      p=[SourcePiece.lift1 v p key hex.choose_spec] := by
    simp only [Tile.Construction.Arm.Passes.liftPieces,dif_pos hex] <;> rfl
  cases hbits : v.bits with
  | nil => exact False.elim (hw hbits)
  | cons bit rest =>
    have hhead := Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head p key bit rest
    have hh :
        ((Tile.Construction.Arm.Passes.passPieces ⟨v,.lift1 p⟩).flatMap fun P =>
            placed f' (P.moves f'.turn)).head?=
        some (f'.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),plainTile f'.turn
          (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
              Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu)) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,hp,List.flatMap_singleton,
          SourcePiece.moves,
        placed,List.map_map,List.head?_map,hbits,hhead,Option.map_some]
      rfl
    intro a b ha hb
    rw [hh] at hb
    cases hb
    rw [Tile.Construction.Arm.Parents.bterm_source,←keyed_placed_eq] at ha
    let xs := Tile.Construction.Return.KeyedReturnLinks.placed f
        (Tile.Construction.Arm.Passes.toCbp ex).returnMoves
    have hn : 0 < xs.length := by
      have he := bterm_ne_nil w side odd ex f
      rw [Tile.Construction.Arm.Parents.bterm_source,←keyed_placed_eq] at he
      exact List.length_pos_of_ne_nil he
    let i := xs.length-1
    have hi : i < xs.length := by dsimp [i];omega
    have hilast : i+1=xs.length := by dsimp [i];omega
    have hx := Tile.Construction.Tower.PredSeams.getElem_of_getLast? xs i hi hilast ha
    have hface :
        (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
            Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu)
          Tile.Construction.Family.SelectKeyedRoute.zm=
        some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd
            (Tile.Construction.Arm.Passes.toCbp ex).key) := by
      have hpar : p=Tile.Construction.Passes.Out.BtermLiftJ.liftParity odd := by cases odd <;> rfl
      rw [hpar]
      exact Tile.Construction.Passes.Out.BtermLiftJ.bterm_launch_eq_lift1_lu side odd bit
    have hc := Tile.Construction.Return.KeyedReturnLinks.return_launch
        (Tile.Construction.Arm.Passes.toCbp ex) f hf
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu) hface i hilast
    rw [hx] at hc
    have hpos : f'.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1))=
        f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
            ((0,18,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
      rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
      congr 1
      funext d
      fin_cases d <;> rfl
    rw [←hpos] at hc
    have hft : f'.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := hf
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,hft] using hc

/-- The actual whole OUT list ends in its chosen BTERM's emitted return. -/
theorem out_last (w : WordVersion) (side : Fin 4) (odd : Bool)
    (he : Nonempty (OutExit w side odd)) (f : NativeFrame) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        placed f (P.moves f.turn)).getLast?=
      (placed f ((SourcePiece.bterm w side odd (Classical.choice he)).moves f.turn)).getLast? := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
      dif_pos he,
    List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [←List.append_assoc,List.getLast?_append_of_ne_nil _
    (bterm_ne_nil w side odd (Classical.choice he) f)]

/-- Every actual original OUT handoff meets its actual complete LIFT pass.
Nonempty output and a live LIFT key come from the advanced original At,
not from a new caller premise. The existing O_at turn datum fixes CBP's renderer. -/
theorem out_lift_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion) (side : Fin 4) (odd : Bool)
    (f : NativeFrame) (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val=s%4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  classical
  by_cases he : Nonempty (OutExit w side odd)
  · let ex := Classical.choice he
    have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).getLast?=
        some (SourcePiece.bterm w side odd ex) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he,
        List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
    have hhand : (SourcePiece.bterm w side odd ex).handoff f=some (.outgoing ctx' f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hnext
    obtain ⟨idx',i',-,hA'⟩ := Tile.Construction.Arm.Passes.adv_at hcb hA hhand
    have hf := Tile.Construction.Arm.Geometry.at_frameCompatible
        (P := SourcePiece.bterm w side odd ex) hs hA
    have hshape : ctx'=⟨w.write (SourcePiece.bterm w side odd ex).output,
        .lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
            f'=f.shift (pos 0 17 0) := by
      simpa only [SourcePiece.handoff,Option.some.injEq,
          Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
        using hhand.symm
    obtain ⟨rfl,rfl⟩ := hshape
    have hw := Tile.Construction.Arm.Parents.at_bits_nonempty hA'
    have hk := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at _ _ _ hcb hA'
    intro a b ha hb
    rw [out_last w side odd he f] at ha
    exact bterm_lift_pass_seam w side odd ex f hf _ hw hk a b ha hb
  · have hz : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=none := by
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.outPieces,
        dif_neg he,List.getLast?_nil,Option.bind_none]
    rw [hz] at hnext
    cases hnext

end

end Tile.Construction.Passes.Out.LiftSeam



end

-- source: Tile.Construction.Passes.Delay.ContinuationSeams
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuationSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece RunContext NativeFrame)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

/-- The *actual* common last raw head move, before native placement. -/
theorem headPiece_last (μ : Mode) (p : Parity) (k : DKey) :
    (headPiece μ p k (nextLaunch μ p k) (-1) 0).getLast? =
      some (pos (-1) 18 0,
        headTile μ p k (nextLaunch μ p k) (-1) 0 finalHeadIndex) := by
  have hL : 0 < (headPoints (-1) 0).length := by
    rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega
  have hi : ¬ finalHeadIndex.val + 1 < (headPoints (-1) 0).length := by
    simp [finalHeadIndex, Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  have hp := (Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry finalHeadIndex hi).1
  unfold headPiece
  rw [List.getLast?_map, Tile.Construction.Arm.Parents.finRange_last hL]
  have he : (⟨(headPoints (-1) 0).length - 1, by omega⟩ :
    Fin (headPoints (-1) 0).length) = finalHeadIndex := by
    apply Fin.ext
    simp [finalHeadIndex, Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  rw [he]
  simp only [Option.map_some]
  apply congrArg some
  apply Prod.ext
  · exact hp
  · rfl

/-- Both continuing original returns have precisely this last *full move*.
    The tail's old prefix is genuinely deleted before taking its last. -/
theorem idle_last (run : DelayRun) (ph : Nat)
    (hk : run.key = .idle ph) :
    (placed run.frame
      ((SourcePiece.delayIdle run ph hk).moves run.frame.turn)).getLast? =
      some (emittedHeadLast run) := by
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  unfold continuingPiece
  rw [List.getLast?_append]
  simp only [zero_sub,zero_add]
  rw [headPiece_last run.mode run.parity (.idle ph)]
  simp only [Option.some_or,Option.map_some,emittedHeadLast,hk]

theorem tail_last (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    (placed run.frame
      ((SourcePiece.delayTail run dep hc).moves run.frame.turn)).getLast? =
      some (emittedHeadLast run) := by
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
  rw [List.getLast?_append]
  simp only [zero_sub,zero_add]
  rw [headPiece_last run.mode run.parity run.key]
  simp only [Option.some_or,Option.map_some]
  rfl

/-- Next source generation advances one exact 17-cell row, with the same
    source word, entry frame, mode and outer turn. -/
theorem shift_shift (frame : NativeFrame) (a b : Position 3) :
    (frame.shift a).shift b=frame.shift (a+b) :=
  congrArg (fun origin => (⟨origin,frame.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place frame a b)

theorem next_frame (run : DelayRun) :
    run.next.frame=run.frame.shift (pos 0 17 0) := by
  change run.entryFrame.shift (pos 0 (17*((run.generation+1:Nat):ℤ)) 0)=
    (run.entryFrame.shift (pos 0 (17*(run.generation:ℤ)) 0)).shift (pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext i
  fin_cases i <;> simp [pos] <;> ring

theorem next_parity (run : DelayRun) :
    run.next.parity = run.parity.flip := by
  rcases run with ⟨w,f,μ,p,g⟩
  have h : g%2=0 ∨ g%2=1 := by omega
  rcases h with h | h
  · have hn : (g+1)%2=1 := by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]
  · have hn : (g+1)%2=0 := by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]

theorem next_word_length (run : DelayRun) :
    run.next.word.bits.length = run.word.bits.length := by
  change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
      (run.generation+1)).length =
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length
  rw [Tile.Construction.Passes.Delay.Word.stageRow_length,
      Tile.Construction.Passes.Delay.Word.stageRow_length]

/-- Checked stage_keys retains the exact generation phase on both
output and idle branches of the original nonfinal stage. -/
theorem continuing_phase (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation <
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits) :
    phaseOf run.key = run.generation % 32 := by
  obtain ⟨hdep,hidle⟩ := Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  by_cases hout : Tile.Construction.Passes.Delay.Transducer.phasePass
      (Tile.Construction.Passes.Delay.Word.outsBefore run.generation)=run.generation
  · have hm : Tile.Construction.Passes.Delay.Word.outsBefore run.generation <
      run.original.bits.length := by
      have hb := Tile.Construction.Passes.Delay.Word.outsBefore_le_last run.original.bits
          run.generation hg.le
      have hsize := hw.2
      omega
    have hk := hdep _ hm
    rw [hout] at hk
    rw [hkey,hk]
    rfl
  · rw [hkey,hidle run.generation hg.le hout]
    rfl

theorem next_control (run : DelayRun)
    (hp : phaseOf run.key = run.generation % 32) :
    nextState run.key = run.next.initial := by
  have hm :
      (run.generation % 32 + 1) % 32 =
        (run.generation + 1) % 32 := by omega
  change startOf ((phaseOf run.key + 1) % 32) false =
    (if run.generation + 1 = 0 then initial
     else startOf ((run.generation+1) % 32) false)
  rw [hp,hm]
  simp

/-- The actual next-pass reader LU is at column zero and carries the
    complete original DELAY source tile, independent of its read bit. -/
theorem next_full_first (run : DelayRun)
    (hL : 0 < run.next.word.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
      ⟨run.next.word,.delay run.next⟩).flatMap fun P =>
        placed run.next.frame (P.moves run.next.frame.turn)).head? =
    some (run.next.frame.place (pos (-1) 1 1),
      Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
        (Tile.Construction.Passes.Delay.Reader.readerTile
          run.mode run.next.parity run.next.initial
          (run.next.word.bits[0]'hL) .lu)) := by
  have h0 := Tile.Construction.Arm.Parents.delayStation_head run.next
    (⟨0,hL⟩ : Fin run.next.word.bits.length) run.next.frame
  have hc : Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.next.word.bits.length
      0=0 := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hL]
    simp [pos]
  have hfirst : (placed run.next.frame
      ((SourcePiece.delayStation run.next (⟨0,hL⟩ :
        Fin run.next.word.bits.length)).moves run.next.frame.turn)).head? =
      some (run.next.frame.place (pos (-1) 1 1),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
          (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
              run.next.initial
            (run.next.word.bits[0]'hL) .lu)) := by
    have hs : Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.delay run.next.initial)
        run.next.word.bits 0=run.next.initial := rfl
    have hm : run.next.mode = run.mode := rfl
    simpa only [Fin.val_zero,hc,hs,hm,Position.translate,zero_add] using h0
  have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap hL
    (fun c : Fin run.next.word.bits.length =>
      placed run.next.frame ((SourcePiece.delayStation run.next c).moves
        run.next.frame.turn)) hfirst
  simpa only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
    List.flatMap_append,List.flatMap_map] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hh

/-- One-frame source match of two *actual fully rendered DELAY* tiles.
    The exceptional gate renderer is preserved; the face here is north LO. -/
theorem head_next_sLink (run : DelayRun)
    (hp : phaseOf run.key = run.generation % 32)
    (hL : 0 < run.next.word.bits.length) :
    SLink (emittedHeadLast run)
      (run.next.frame.place (pos (-1) 1 1),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
          (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
            run.next.initial (run.next.word.bits[0]'hL) .lu)) := by
  have hf := next_frame run
  have hpar := next_parity run
  have hs := next_control run hp
  have hraw :
      (headTile run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0
        finalHeadIndex) zp =
      some (nextLaunch run.mode run.parity run.key) := by
    exact Tile.Construction.Passes.Delay.HeadConsumer.head_final_output
      run.mode run.parity run.key finalHeadIndex
      (by simp [finalHeadIndex,Tile.Construction.Passes.Delay.HeadGeometry.head_length])
  have hin :
      (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
        run.next.initial (run.next.word.bits[0]'hL) .lu) zm =
      some (nextLaunch run.mode run.parity run.key) := by
    rw [hpar,←hs]
    rfl
  have hbond := Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink
    run.frame (pos (-1) 18 0) (pos (-1) 18 1)
    (headTile run.mode run.parity run.key
      (nextLaunch run.mode run.parity run.key) (-1) 0 finalHeadIndex)
    (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
      run.next.initial (run.next.word.bits[0]'hL) .lu)
    zp (by decide) (nextLaunch run.mode run.parity run.key) hraw
    (by simpa only [show zp.opposite=zm from by decide] using hin)
  have hpos : run.next.frame.place (pos (-1) 1 1)=run.frame.place (pos (-1) 18 1) := by
    rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext e
    fin_cases e <;> rfl
  have hturn : run.next.frame.turn=run.frame.turn := by rw [hf];rfl
  rw [hpos,hturn]
  exact hbond

theorem idle_end (run : DelayRun) (ph : Nat) (hk : run.key=.idle ph) :
    Tile.Construction.Arm.Passes.delayEnd run=[SourcePiece.delayIdle run ph hk] := by
  unfold Tile.Construction.Arm.Passes.delayEnd
  split
  · rename_i ph' hcase
    have he : ph'=ph := DKey.idle.inj (hcase.symm.trans hk)
    subst ph'
    rfl
  · rename_i ph' bit first final hcase
    cases hcase.symm.trans hk
  · rename_i hcase
    cases hcase.symm.trans hk

theorem tail_end (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first false)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    Tile.Construction.Arm.Passes.delayEnd run=
      [SourcePiece.delayNew run ⟨ph,bit,first,false,hk⟩,
       SourcePiece.delayTail run ⟨ph,bit,first,false,hk⟩ hc] := by
  unfold Tile.Construction.Arm.Passes.delayEnd
  split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
  rename_i ph' hcase
  have hbad := hk.symm.trans hcase
  cases hbad

/-- The original continuation metadata in each actual continuing branch. -/
theorem continuing_passNext (run : DelayRun) (f : NativeFrame)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f=
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame) := by
  cases hk : run.key with
  | idle ph =>
    simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
        Tile.Construction.Arm.Passes.delayPieces,
      idle_end run ph hk,List.getLast?_append,List.getLast?_singleton,Option.some_or,
          Option.bind_some]
    rfl
  | deposit ph bit first final =>
    cases final with
    | false =>
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.delayPieces,
        tail_end run ph bit first hk hc,List.getLast?_append,List.getLast?_cons_cons,
        List.getLast?_singleton,Option.some_or,Option.bind_some]
      rfl
    | true => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true] at hc
  | dormant => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true]
                  at hc

/-- The whole old generation ends at the emitted head, including after
actual deletion of the old prefix in the repaired deposit tail. -/
theorem continuing_full_last (run : DelayRun)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      placed run.frame (P.moves run.frame.turn)).getLast?=some (emittedHeadLast run) := by
  cases hk : run.key with
  | idle ph =>
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
        idle_end run ph hk,
      List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.getLast?_append,
      idle_last run ph hk,Option.some_or]
  | deposit ph bit first final =>
    cases final with
    | false =>
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
          tail_end run ph bit first hk hc,
        List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.getLast?_append,tail_last run ⟨ph,bit,first,false,hk⟩ hc,Option.some_or]
    | true => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true] at hc
  | dormant => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true]
                  at hc

/-- The original At clause supplies the two exact scheduler facts. -/
theorem scheduled_run_data
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f) :
    f = run.frame ∧
      Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits ∧
      run.generation ≤
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
  have hcl := hA.2.2.2.2
  cases hs : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j =>
      rw [hs] at hcl
      obtain ⟨r,hctx,hframe,_,_,_,hw,hG⟩ := hcl
      have hr : r = run := by
        have hk := congrArg RunContext.kind hctx
        simpa only [RunContext.kind,
          Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq] using hk.symm
      subst r
      refine ⟨hframe,?_,hG⟩
      rw [hw]
      exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  | out =>
      rw [hs] at hcl
      cases hcl.2.2.1
  | lift =>
      rw [hs] at hcl
      rcases hcl.2 with ⟨_,⟨p,hk⟩,_⟩ |
        ⟨_,⟨p,hk⟩,_⟩ | ⟨_,⟨p,hk⟩,_⟩ <;>
        cases hk
  | trv j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,⟨p,hk⟩,_⟩
      cases hk
  | tdm j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk
  | tdn =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk

/-- **Requested original complete-list seam**, for precisely an actual
    idle or nonfinal-deposit/tail scheduled generation. Key branches are
    identified by the *original* continuing Boolean; this is not an added
    port, header, geometry or future-registration premise. -/
theorem scheduled_delay_continuing_interpass
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
        some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame) ∧
      Seam
        ((Tile.Construction.Arm.Passes.passPieces
          ⟨run.word,.delay run⟩).flatMap fun P =>
            placed f (P.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces
          ⟨run.next.word,.delay run.next⟩).flatMap fun P =>
            placed run.next.frame (P.moves run.next.frame.turn)) := by
  obtain ⟨hf,hw,hG⟩ := scheduled_run_data run f hA
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hG hc
  have hp := continuing_phase run hw hlt
  have hL : 0 < run.next.word.bits.length := by
    rw [next_word_length]
    have hlen := hA.2.2.1
    have hscale := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change run.word.bits.length = _ at hlen
    omega
  refine ⟨continuing_passNext run f hc,?_⟩
  subst f
  intro a b ha hb
  rw [continuing_full_last run hc] at ha
  rw [next_full_first run hL] at hb
  cases ha
  cases hb
  exact head_next_sLink run hp hL

/-- The continuing branch of an actual original handoff, with the same
arbitrary successor object used by the arm recursion. -/
theorem scheduled_delay_continuing_of_next
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (ctx' : RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f=some
        (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have h := scheduled_delay_continuing_interpass run f hA hc
  have hn := h.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact h.2

end

end Tile.Construction.Passes.Delay.ContinuationSeams



end

-- source: Tile.Construction.Arm.Serial
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Serial

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Intake.DeliveryLinks (Serial)

noncomputable section

/-- Compare the produced actual target with the same source's outgoing
handoff; no new assumption about the future receiver is involved. -/
theorem seam_of_target {ctx next target : RunContext}
    {f nf tf : NativeFrame}
    (hp : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing next nf) ∧
      Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
          placed f (P.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces next).flatMap fun P =>
            placed nf (P.moves nf.turn)))
    (ht : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  have he := hp.1.symm.trans ht
  simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact hp.2

/-- The actual route chosen in travelPieces is pinned to the same observed
live key. The prefix stations remain unchanged. -/
theorem travel_last_piece (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
      some (.live key)) :
    (Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).getLast? =
      some (.travelRoute w p mode key hk) := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces]
  split
  · rename_i h
    have he : h.choose = key := by
      simpa only [Option.some.injEq,Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] using
        h.choose_spec.symm.trans hk
    cases he
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  · rename_i h
    exact False.elim (h ⟨key,hk⟩)

/-- All non-DELAY scheduled handoffs use already checked complete-pass
seams. DELAY's continuing/final split is assembled separately. -/
theorem non_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hnd : ∀ run, ctx.kind ≠ .delay run)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      exact Tile.Construction.Passes.Out.LiftSeam.out_lift_at w side odd f hcb hs hA target tf hnext
  | lift1 p =>
      exact Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_copy0_at w p f hcb hA target tf
          hnext
  | copy p j mode =>
      fin_cases j
      · exact Tile.Construction.Passes.Lift.CopyHandoffSeams.copy0_copy1_at w p mode f hA target tf
          hnext
      · exact seam_of_target (Tile.Construction.Travel.CopyTravelSeam.copy1_travel_at w p mode f hA)
          hnext
  | travel p mode =>
      obtain ⟨key,hk,hh,-,-,hseam⟩ :=
        Tile.Construction.Travel.HandoffSeams.travel_at_actual_next_seam w p mode f hcb hA
      have ht : Tile.Construction.Arm.Passes.passNext ⟨w,.travel p mode⟩ f =
          some (.outgoing (Tile.Construction.Travel.HandoffSeams.actualNextCtx
            (w.write (SourcePiece.travelRoute w p mode key hk).output) p key
            (f.shift (pos 0 17 0))) (f.shift (pos 0 17 0))) := by
        simpa only [Tile.Construction.Arm.Passes.passNext,travel_last_piece w p mode key hk,
          Option.bind_some] using hh
      exact seam_of_target ⟨ht,hseam⟩ hnext
  | delay run => exact False.elim (hnd run rfl)
  | tdm j mode p =>
      by_cases hj : j.val < 2
      · let j0 : Fin 2 := ⟨j.val,hj⟩
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdm_interpass w j0 mode
              p f hA) hnext
      · have he : j = (2 : Fin 3) := by
          apply Fin.ext
          change j.val = 2
          omega
        subst j
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdm2_delay_seam w mode p
              f hA) hnext
  | tdn j p =>
      by_cases hj : j.val < 11
      · let j0 : Fin 11 := ⟨j.val,hj⟩
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdn_interpass w j0 p f
              hA) hnext
      · have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).getLast? =
            some (.tdnRoute w j p) := by
          simp only [Tile.Construction.Arm.Passes.passPieces,List.getLast?_append,
            List.getLast?_singleton,Option.some_or]
        simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some,
          SourcePiece.handoff,dif_neg hj] at hnext
        cases hnext

/-- A final DELAY deposit's actual last piece is the emitted repaired
new path, so its checked handoff controls the complete pass seam. -/
theorem final_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (ph : Nat) (bit first : Bool) (hk : run.key = .deposit ph bit first true)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
      fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hk⟩
  have he : Tile.Construction.Arm.Passes.delayEnd run = [P] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph' hcase
      cases (hk.symm.trans hcase)
    · rename_i ph' b' first' fin' hcase
      have hh := hk.symm.trans hcase
      cases hh
      simp [hk,Tile.Construction.Passes.Delay.West.continuing,P]
    · rename_i hcase
      cases (hk.symm.trans hcase)
  have hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? = some P := by
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,he,
      List.getLast?_append,List.getLast?_singleton,Option.some_or]
  obtain ⟨next,nf,hh,hseam⟩ :=
    Tile.Construction.Passes.Delay.TravelSeam.scheduled_delay_travel_seam run f hA ph bit first hk
  apply seam_of_target (next := next) (nf := nf) ⟨?_,hseam⟩ hnext
  simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hh

/-- A dormant DELAY pass can emit stations, but none of those source pieces
has an outgoing handoff. No later pass is skipped behind an empty list. -/
theorem dormant_next_none (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame) (hk : run.key = .dormant) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f = none := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all
  unfold Tile.Construction.Arm.Passes.passNext
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => rfl
  | some P =>
    have hm := List.mem_of_getLast? hl
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,he,
      List.append_nil,List.mem_map,List.mem_finRange,true_and] at hm
    obtain ⟨c,rfl⟩ := hm
    rfl

/-- Every actual scheduled outgoing handoff joins the two complete
original passes. All branch metadata comes from At and the source handoff. -/
theorem pass_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  classical
  by_cases hd : ∃ run, ctx.kind = .delay run
  · obtain ⟨run,hk⟩ := hd
    have he := Tile.Construction.Arm.Passes.at_delay hA run hk
    subst ctx
    cases hk : run.key with
    | idle ph =>
        exact Tile.Construction.Passes.Delay.ContinuationSeams.scheduled_delay_continuing_of_next
            run f hA
          (by simp only [hk,Tile.Construction.Passes.Delay.West.continuing]) target tf hnext
    | deposit ph bit first final =>
        cases final with
        | false =>
            exact
                Tile.Construction.Passes.Delay.ContinuationSeams.scheduled_delay_continuing_of_next
                run f hA
              (by simp only [hk,Tile.Construction.Passes.Delay.West.continuing]) target tf hnext
        | true => exact final_delay_next_seam run f hA ph bit first hk target tf hnext
    | dormant =>
        rw [dormant_next_none run f hk] at hnext
        cases hnext
  · exact non_delay_next_seam ctx f hcb hs hA (fun run hk => hd ⟨run,hk⟩)
      target tf hnext

theorem block_ne_nil_of_piece (ctx : RunContext) (f : NativeFrame)
    (P : SourcePiece) (hmem : P ∈ Tile.Construction.Arm.Passes.passPieces ctx)
    (hne : placed f (P.moves f.turn) ≠ []) : block ctx f ≠ [] := by
  intro he
  cases hm : placed f (P.moves f.turn) with
  | nil => exact hne hm
  | cons a tail =>
      have ha : a ∈ block ctx f := List.mem_flatMap.mpr
        ⟨P,hmem,by rw [hm]; simp⟩
      rw [he] at ha
      cases ha

/-- Every scheduled productive pass has an actual emitted move. The OUT
condition is carried only at its initial activation and impossible later. -/
theorem scheduled_block_ne_nil {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} {ctx : RunContext} {f : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .out →
        Tile.Construction.Arm.Passes.OutLive ctx) :
    block ctx f ≠ [] := by
  classical
  have hw := Tile.Construction.Arm.Parents.at_bits_nonempty hA
  have hL : 0 < ctx.word.bits.length := List.length_pos_of_ne_nil hw
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      have he : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) := by
        by_contra hn
        obtain ⟨P,hP,-⟩ := Tile.Construction.Arm.Passes.pass_last hcb hA hout
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
            dif_neg hn,
          List.getLast?_nil,reduceCtorEq] at hP
      let ex := Classical.choice he
      apply block_ne_nil_of_piece _ f (.bterm w side odd ex)
      · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he]
        apply List.mem_append_right
        simp [ex]
      · rw [Tile.Construction.Arm.Parents.bterm_source]
        change Tile.Construction.Return.KeyedReturnLinks.placed f
            (Tile.Construction.Arm.Passes.toCbp ex).returnMoves ≠ []
        rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
        obtain ⟨rest,hr⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (w.bits.length-1)
        simp [hr]
  | lift1 p =>
      have he := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at w p f hcb hA
      apply block_ne_nil_of_piece _ f (.lift1 w p he.choose he.choose_spec)
      · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
          dif_pos he,
          List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn0 (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
            Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits ≠ [] := by
          rw [hbits]
          exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
              (Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head p key b tail)
        have hn := hn0 he.choose
        intro hz
        have hl := congrArg List.length hz
        simp only [placed,SourcePiece.moves,List.length_map,List.length_nil] at hl
        have hp := List.length_pos_of_ne_nil hn
        omega
  | copy p j mode =>
      apply block_ne_nil_of_piece _ f (.copy w p j mode)
      · simp only [Tile.Construction.Arm.Passes.passPieces,List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn : Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mode w.bits ≠ [] := by
          rw [hbits]
          exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
              (Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head p j mode b tail)
        intro hz
        have hl := congrArg List.length hz
        simp only [placed,SourcePiece.moves,List.length_map,List.length_nil] at hl
        have hp := List.length_pos_of_ne_nil hn
        omega
  | travel p mode =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.travelStation w p mode c)
      · change SourcePiece.travelStation w p mode c ∈
          (List.finRange w.bits.length).map (SourcePiece.travelStation w p mode) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.travelStation_head w p mode c f)
  | delay run =>
      have he := Tile.Construction.Arm.Passes.at_delay hA run rfl
      have hew : w = run.word := congrArg RunContext.word he
      subst w
      let c : Fin run.word.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.delayStation run c)
      · change SourcePiece.delayStation run c ∈
          (List.finRange run.word.bits.length).map (SourcePiece.delayStation run) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.delayStation_head run c f)
  | tdm j mode p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdmStation w j mode p c)
      · change SourcePiece.tdmStation w j mode p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdmStation w j mode p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.tdmStation_head w j mode p c f)
  | tdn j p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdnStation w j p c)
      · change SourcePiece.tdnStation w j p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdnStation w j p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.tdnStation_head w j p c f)

theorem whole_succ (k : Nat) (ctx : RunContext) (f : NativeFrame) :
    whole (k+1) ctx f =
      block ctx f ++
        match Tile.Construction.Arm.Passes.passNext ctx f with
        | some (.outgoing ctx' f') => whole k ctx' f'
        | _ => [] := by
  cases hn : Tile.Construction.Arm.Passes.passNext ctx f with
  | none => simp [whole,block,Tile.Construction.Arm.Passes.armFrom,hn,List.flatMap_map,
      Function.comp_def]
  | some target =>
      cases target <;> simp [whole,block,Tile.Construction.Arm.Passes.armFrom,hn,List.flatMap_map,
          Function.comp_def]

/-- Every recursive OUT is impossible after a strict handoff advance.
    This is the same arithmetic argument as armFrom_last, no new invariant. -/
theorem no_new_out
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f =
      some (.outgoing ctx' f')) :
    ∃ idx' i', Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx' i' ctx' f' ∧
      (Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx' = .out →
        Tile.Construction.Arm.Passes.OutLive ctx') := by
  unfold Tile.Construction.Arm.Passes.passNext at hnext
  obtain ⟨P,hP,hh⟩ := Option.bind_eq_some_iff.mp hnext
  have hPc := Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk)
    P (List.mem_of_getLast? hP)
  have hAP : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context f := by
    rw [hPc]
    exact hA
  obtain ⟨idx',i',hadv,hA'⟩ :=
    Tile.Construction.Arm.Passes.adv_at hcb hAP hh
  refine ⟨idx',i',hA',?_⟩
  intro hseg
  obtain ⟨hidx0,hi0⟩ :=
    Tile.Construction.Arm.Passes.at_out hA' hseg
  rcases hadv with ⟨hidx,hi⟩ | ⟨hidx,hi⟩ <;> omega

/-- Simultaneous seriality and first-move preservation prevents a vacant
seam from skipping an empty intermediate pass. -/
theorem whole_serial_head
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4) :
    ∀ (k : Nat) {idx i : Nat} {ctx : RunContext}
      {f : NativeFrame},
      Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f →
      (Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .out →
        Tile.Construction.Arm.Passes.OutLive ctx) →
      Serial (whole k ctx f) ∧
      (k ≠ 0 → (whole k ctx f).head? = (block ctx f).head?)
  | 0, _, _, _, _, _, _ =>
      ⟨Tile.Construction.Intake.DeliveryLinks.serial_nil,by
        intro hk
        exact (hk rfl).elim⟩
  | k+1, idx, i, ctx, f, hA, hout => by
      have hb : Serial (block ctx f) :=
        Tile.Construction.Arm.Parents.pass_at_serial ctx f hcb hs hA
      have hp : block ctx f ≠ [] := scheduled_block_ne_nil hcb hA hout
      cases hnext : Tile.Construction.Arm.Passes.passNext ctx f with
      | none =>
          have hh : whole (k+1) ctx f = block ctx f := by
            rw [whole_succ,hnext]
            simp
          refine ⟨by rw [hh]; exact hb,?_⟩
          intro _
          rw [hh]
      | some target =>
        cases target with
        | q6 w p f' =>
            have hh : whole (k+1) ctx f = block ctx f := by
              rw [whole_succ,hnext]
              simp
            refine ⟨by rw [hh]; exact hb,?_⟩
            intro _
            rw [hh]
        | outgoing ctx' f' =>
            obtain ⟨idx',i',hA',hout'⟩ :=
              no_new_out hcb hA hnext
            obtain ⟨ht,htHead⟩ :=
              whole_serial_head hcb hs
                k hA' hout'
            have hj : Seam (block ctx f) (whole k ctx' f') := by
              by_cases hk : k=0
              · subst k
                intro a b ha hb'
                simp [whole,Tile.Construction.Arm.Passes.armFrom] at hb'
              · exact Tile.Construction.Passes.Fup.Links.seam_congr
                  (pass_next_seam ctx f hcb hs hA ctx' f' hnext) rfl (htHead hk)
            have hserial : Serial
                (block ctx f ++ whole k ctx' f') :=
              Tile.Construction.Passes.Fup.Links.serial_append_of_seam hb ht hj
            have hhead :
                (block ctx f ++ whole k ctx' f').head? =
                  (block ctx f).head? :=
              Tile.Construction.Intake.DeliveryPrefixParents.head_append_nonempty
                (block ctx f) (whole k ctx' f') hp
            refine ⟨?_,?_⟩
            · simpa only [whole_succ,hnext] using hserial
            · intro _
              simpa only [whole_succ,hnext] using hhead

/-- The complete actual outgoing arm is serial for its anchored canonical
root. A nonproductive initial OUT emits no arm; no exit premise is added. -/
theorem armMoves_serial_proof
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {root : Root}
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Serial (Tile.Construction.Arm.Passes.armMoves root bay fork) := by
  classical
  by_cases hex : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit
      (root.bayWord bay fork) root.side (!root.fanParity))
  · obtain ⟨s,hs,hA⟩ := Tile.Construction.Arm.Passes.out_at ha hc bay fork
    have hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay 0 = .out →
        Tile.Construction.Arm.Passes.OutLive (Tile.Construction.Arm.Passes.outCtx root bay
            fork) := by
      intro _ side odd hk
      simp only [Tile.Construction.Arm.Passes.outCtx,RunKind.out.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact hex
    change Serial (whole (Tile.Construction.Arm.Passes.armFuel root.content.n bay)
      (Tile.Construction.Arm.Passes.outCtx root bay fork) (root.bayFrame bay))
    exact (whole_serial_head (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hc) hs _ hA
        hout).1
  · cases hk : Tile.Construction.Arm.Passes.armFuel root.content.n bay with
    | zero => simpa only [Tile.Construction.Arm.Passes.armMoves,Tile.Construction.Arm.Passes.arm,hk,
        Tile.Construction.Arm.Passes.armFrom,List.flatMap_nil] using
            Tile.Construction.Intake.DeliveryLinks.serial_nil
    | succ k =>
        have he : Tile.Construction.Arm.Passes.passPieces (Tile.Construction.Arm.Passes.outCtx root
            bay fork) = [] := by
          simp only [Tile.Construction.Arm.Passes.outCtx,Tile.Construction.Arm.Passes.passPieces,
            Tile.Construction.Arm.Passes.outPieces,dif_neg hex]
        have hn : Tile.Construction.Arm.Passes.passNext (Tile.Construction.Arm.Passes.outCtx root
            bay fork)
            (root.bayFrame bay) = none := by
          simp only [Tile.Construction.Arm.Passes.passNext,he,List.getLast?_nil,Option.bind_none]
        simpa only [Tile.Construction.Arm.Passes.armMoves,Tile.Construction.Arm.Passes.arm,hk,
          Tile.Construction.Arm.Passes.armFrom,he,hn,List.map_nil,List.nil_append,List.flatMap_nil]
          using Tile.Construction.Intake.DeliveryLinks.serial_nil

end

end Tile.Construction.Arm.Serial



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Serial in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Intake.DeliveryMoves (placed) in
open Tile.Construction.Passes.Fup.Links (Seam) in
open Tile.Construction.Intake.DeliveryLinks (Serial) in
theorem solution :
    ∀ {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {root : Root}
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
    Serial (Tile.Construction.Arm.Passes.armMoves root bay fork) :=
  @Tile.Construction.Arm.Serial.armMoves_serial_proof
end
