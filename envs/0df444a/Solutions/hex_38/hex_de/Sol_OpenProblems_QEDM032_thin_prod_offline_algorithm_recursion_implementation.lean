-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_implementation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T19:18:09.834097+00:00
-- url     : https://prove2.me/submissions/9f7da76b-8de6-4136-b710-ad87a5f0008b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Theorems.hex_14.hex_53.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_pad
import Theorems.hex_01.hex_04.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded

/-!
# QED-M032: word-RAM implementation of the pruned five-term recursion

This file reduces `thin_prod_offline_algorithm_recursion_implementation` to two children:

* `thin_prod_offline_algorithm_recursion_pad` supplies a halt-free program that rewrites the
  encoding of a thin instance into the encoding of its padded form, within `scanOps`;
* `thin_prod_offline_algorithm_recursion_padded` supplies the pruned five-term recursion on a
  padded instance, within `4 * leafOps + 2 * encodingOps + 2 * setupOps`.

The parent concatenates the two programs, relocates the jumps of the second, and adds the budgets.
The composition lemmas (`wfProg_append_reloc`, `runs_append_of_lt`, `runsFrom_place`) are proved
here; the two children are the only unproved inputs.
-/

namespace OpenProblems.QEDM032
noncomputable section

lemma relocProg_length (off : ℕ) (prog : List WRInstr) :
    (relocProg off prog).length = prog.length := by
  simp [relocProg]

lemma relocProg_getElem? (off : ℕ) (prog : List WRInstr) (i : ℕ) :
    (relocProg off prog)[i]? = (prog[i]?).map (shiftIns off) := by
  simp [relocProg]

lemma relocProg_getElem?_some (off : ℕ) (prog : List WRInstr) {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) :
    (relocProg off prog)[i]? = some (shiftIns off ins) := by
  rw [relocProg_getElem?, h]
  rfl

lemma shiftIns_jumpTarget (off : ℕ) (ins : WRInstr) (t : ℕ)
    (h : wrJumpTarget ins = some t) :
    wrJumpTarget (shiftIns off ins) = some (t + off) := by
  cases ins <;> simp_all [wrJumpTarget, shiftIns]

lemma shiftIns_eq_halt_iff (off : ℕ) (ins : WRInstr) :
    shiftIns off ins = .halt ↔ ins = .halt := by
  cases ins <;> simp [shiftIns]

lemma runsWithin_iff_runsFrom {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t : ℕ}
    {out : List ℕ} :
    RunsWithin prog w input t out ↔ RunsFrom prog w (wrInit w input) t out := Iff.rfl

/-- The `halt` instruction is at the last index of a well-formed program. -/
lemma wf_last (prog : List WRInstr) (hWF : WFProg prog) :
    prog[prog.length - 1]? = some .halt := by
  have h := hWF.2
  simpa [List.getLast?_eq_getElem?] using h

lemma wf_length_pos {prog : List WRInstr} (hWF : WFProg prog) : 0 < prog.length := by
  cases prog with
  | nil => simp [WFProg] at hWF
  | cons a l => simp

lemma getElem?_some_lt {prog : List WRInstr} {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) : i < prog.length := by
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- In a well-formed program, the successor of a non-`halt` instruction stays inside. -/
lemma wf_succ_lt (prog : List WRInstr) (hWF : WFProg prog) {i : ℕ} {ins : WRInstr}
    (hi : prog[i]? = some ins) (hne : ins ≠ .halt) :
    i + 1 < prog.length := by
  have hi' := getElem?_some_lt hi
  by_contra h
  have hlen : i + 1 = prog.length := by omega
  have hlast := wf_last prog hWF
  rw [← hlen] at hlast
  simp only [Nat.add_sub_cancel] at hlast
  rw [hi] at hlast
  simp only [Option.some.injEq] at hlast
  exact hne hlast

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma placed_getElem? (A B P : List WRInstr) (pre : ℕ) (hA : A.length = pre)
    {i : ℕ} (hi : i < P.length) {ins : WRInstr} (hins : P[i]? = some ins) :
    (A ++ (relocProg pre P ++ B))[pre + i]? = some (shiftIns pre ins) := by
  rw [List.getElem?_append_right (by simp only [hA]; omega)]
  rw [show pre + i - A.length = i by simp only [hA]; omega]
  rw [List.getElem?_append_left (by simp only [relocProg_length]; omega)]
  exact relocProg_getElem?_some pre P hins

lemma placed_step_nonhalt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (hpc : s.pc < P.length) {ins : WRInstr}
    (hins : P[s.pc]? = some ins) (hne : ins ≠ .halt) :
    wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }
      = { wrStep P w (fun _ => 0) s with pc := pre + (wrStep P w (fun _ => 0) s).pc } := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  cases ins with
  | const d c => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | load d a => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | store a r => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | add d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | sub d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | mul d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | div d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | band d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bxor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shl d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shr d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | rand d => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | halt => exact absurd rfl hne
  | jmp t =>
    have ht : t < P.length := hWF.1 pc (.jmp t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    congr 1
    omega
  | jz a t =>
    have ht : t < P.length := hWF.1 pc (.jz a t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega
  | jlt a b t =>
    have ht : t < P.length := hWF.1 pc (.jlt a b t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega

lemma placed_step_halt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (s : WRCfg) (hpc : s.pc < P.length)
    (hins : P[s.pc]? = some .halt) :
    WRHalted (A ++ (relocProg pre P ++ B))
        (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }) ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).reg
        = (wrStep P w (fun _ => 0) s).reg ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).mem
        = (wrStep P w (fun _ => 0) s).mem ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).rc
        = (wrStep P w (fun _ => 0) s).rc := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  simp only [wrStep, hins, hplaced, shiftIns]
  refine ⟨?_, trivial, trivial, trivial⟩
  unfold WRHalted
  simp

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) :
    (wrStep P w (fun _ => 0) s).pc ≤ P.length := by
  by_cases hlt : s.pc < P.length
  · obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | load d a =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | store a r =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | rand d =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | halt =>
      simp [wrStep, hins]
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins]; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jz a t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jlt a b t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
  · have hnone : P[s.pc]? = none := List.getElem?_eq_none (by omega)
    simp [wrStep, hnone]
    omega

lemma wf_iterate_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) (t : ℕ) :
    ((wrStep P w (fun _ => 0))^[t] s).pc ≤ P.length := by
  induction t generalizing s with
  | zero => simpa using hs
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (wf_step_pc_le P hWF w s hs)

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_eq_length_iff (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    {ins : WRInstr} (hins : P[s.pc]? = some ins) :
    (wrStep P w (fun _ => 0) s).pc = P.length ↔ ins = .halt := by
  constructor
  · intro h
    by_contra hne
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | load d a =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | store a r =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | rand d =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins] at h; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | halt => exact absurd rfl hne
  · intro h
    subst h
    simp [wrStep, hins]

lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

lemma iterate_halted {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hs : WRHalted prog s) (t : ℕ) :
    (wrStep prog w tape)^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wrStep_halted _ _ _ _ hs]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

/-- Simulation invariant for a program placed after a prefix. -/
def SimInv (A B P : List WRInstr) (pre w t : ℕ) (s : WRCfg) : Prop :=
  let c := (wrStep P w (fun _ => 0))^[t] s
  let d := (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0))^[t] { s with pc := pre + s.pc }
  c.pc ≤ P.length ∧
    (c.pc < P.length → d = { c with pc := pre + c.pc }) ∧
    (c.pc = P.length →
      WRHalted (A ++ (relocProg pre P ++ B)) d ∧
        d.reg = c.reg ∧ d.mem = c.mem ∧ d.rc = c.rc)

lemma simInv_induction (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) :
    ∀ (t : ℕ) (s : WRCfg), s.pc < P.length → SimInv A B P pre w t s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    unfold SimInv
    dsimp only
    simp only [Function.iterate_zero_apply]
    refine ⟨by omega, ?_, ?_⟩
    · simp
    · intro h; omega
  | succ t ih =>
    intro s hs
    obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    by_cases hhalt : ins = .halt
    · subst hhalt
      have hc1 : (wrStep P w (fun _ => 0) s).pc = P.length := by
        simp [wrStep, hins]
      have hd1 := placed_step_halt A B P pre w hA s hs hins
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hc1halt : WRHalted P (wrStep P w (fun _ => 0) s) := by
        unfold WRHalted; omega
      rw [iterate_halted hc1halt t, iterate_halted hd1.1 t]
      refine ⟨by omega, ?_, ?_⟩
      · intro h; omega
      · intro h
        exact ⟨hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2⟩
    · have hc1lt : (wrStep P w (fun _ => 0) s).pc < P.length := by
        have hle := wf_step_pc_le P hWF w s (by omega)
        have hne : (wrStep P w (fun _ => 0) s).pc ≠ P.length := by
          intro h
          exact hhalt ((wf_step_eq_length_iff P hWF w s hins).mp h)
        omega
      have hd1 := placed_step_nonhalt A B P pre w hA hWF s hs hins hhalt
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hd1]
      exact ih (wrStep P w (fun _ => 0) s) hc1lt

lemma runsFrom_place (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (t : ℕ) (out : List ℕ)
    (hs : s.pc < P.length) (h : RunsFrom P w s t out) :
    RunsFrom (A ++ (relocProg pre P ++ B)) w { s with pc := pre + s.pc } t out := by
  obtain ⟨hhalt, hout⟩ := h
  have hsim := simInv_induction A B P pre w hA hWF t s hs
  unfold SimInv at hsim
  dsimp only at hsim
  obtain ⟨hle, hlt, heq⟩ := hsim
  have hcpc : ((wrStep P w (fun _ => 0))^[t] s).pc = P.length := by
    have := hhalt
    unfold WRHalted at this
    omega
  obtain ⟨hdhalt, hdreg, hdmem, hdrc⟩ := heq hcpc
  refine ⟨hdhalt, ?_⟩
  unfold wrOutput
  rw [hdreg, hdmem]
  exact hout


end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

/-! ### Output projections -/

lemma wrOutput_length (s : WRCfg) : (wrOutput s).length = s.reg 0 := by
  simp [wrOutput]

lemma wrOutput_getD (s : WRCfg) {a : ℕ} (ha : a < (wrOutput s).length) :
    s.mem a = (wrOutput s).getD a 0 := by
  have hlen : a < s.reg 0 := by rwa [wrOutput_length] at ha
  unfold wrOutput at ha ⊢
  rw [List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_range]

/-! ### Running a halt-free prefix -/

lemma wrStep_append_left {Q rest : List WRInstr} {w : ℕ} {s : WRCfg}
    (h : s.pc < Q.length) (hno : ∀ ins, Q[s.pc]? = some ins → ins ≠ .halt) :
    wrStep (Q ++ rest) w (fun _ => 0) s = wrStep Q w (fun _ => 0) s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at h ⊢
  have hget : (Q ++ rest)[pc]? = Q[pc]? := List.getElem?_append_left h
  cases hq : Q[pc]? with
  | none => simp [wrStep, hget, hq]
  | some ins =>
      have hne := hno ins hq
      cases ins <;> simp_all [wrStep, hget, hq]

lemma runs_append_of_lt {Q rest : List WRInstr} {w : ℕ} {s : WRCfg}
    (hno : ∀ (i : ℕ) (ins : WRInstr), Q[i]? = some ins → ins ≠ .halt) :
    ∀ t, (∀ j, j < t → ((wrStep Q w (fun _ => 0))^[j] s).pc < Q.length) →
      (wrStep (Q ++ rest) w (fun _ => 0))^[t] s = (wrStep Q w (fun _ => 0))^[t] s
  | 0, _ => rfl
  | t + 1, h => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [runs_append_of_lt hno t (fun j hj => h j (by omega))]
      have hpc := h t (by omega)
      have hins : ∃ ins, Q[((wrStep Q w (fun _ => 0))^[t] s).pc]? = some ins := by
        cases hq : Q[((wrStep Q w (fun _ => 0))^[t] s).pc]? with
        | none =>
            exfalso
            have := List.getElem?_eq_none_iff.mp hq
            omega
        | some ins => exact ⟨ins, rfl⟩
      obtain ⟨ins, hins⟩ := hins
      exact wrStep_append_left hpc (fun ins' h' => hno _ ins' h')

/-! ### The composite program -/

lemma wrJumpTarget_shiftIns (off : ℕ) (ins : WRInstr) :
    wrJumpTarget (shiftIns off ins) = (wrJumpTarget ins).map (fun t => t + off) := by
  cases ins <;> simp [wrJumpTarget, shiftIns]

lemma wfProg_append_reloc {Q P : List WRInstr} (hQ : WFProgNoHalt Q) (hP : WFProg P) :
    WFProg (Q ++ relocProg Q.length P) := by
  constructor
  · intro i ins t hi ht
    by_cases hlt : i < Q.length
    · have hins : Q[i]? = some ins := by
        rw [← List.getElem?_append_left hlt]
        exact hi
      have := hQ.1 i ins t hins ht
      simp only [List.length_append, relocProg_length]
      omega
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [relocProg_getElem?, Option.map_eq_some_iff] at hi
      obtain ⟨ins', hins', rfl⟩ := hi
      rw [wrJumpTarget_shiftIns, Option.map_eq_some_iff] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      have := hP.1 _ ins' t' hins' ht'
      simp only [List.length_append, relocProg_length]
      omega
  · rw [List.getLast?_append]
    have hlast : (relocProg Q.length P).getLast? = some .halt := by
      rw [show relocProg Q.length P = P.map (shiftIns Q.length) from rfl]
      rw [List.getLast?_map, hP.2]
      rfl
    rw [hlast]
    simp

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

lemma wrPairs_length : ∀ l : List (ℕ × ℕ), (wrPairs l).length = 2 * l.length
  | [] => rfl
  | p :: l => by
      simp only [wrPairs, List.length_cons]
      rw [wrPairs_length l]
      omega

lemma thin_enc_length {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    x.enc.length = 3 + x.N * x.D + x.D * x.N + 2 * x.pairs.length := by
  simp [ThinInst.enc, wrPairs_length]
  omega

lemma pad_enc_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    x.enc.length = 3 + x.N * x.D + x.D * x.N + 2 * x.pairs.length := by
  simp [PadInst.enc, wrPairs_length]
  omega

lemma padInst_enc_length {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    (padInst x).enc.length ≤ 4 * x.enc.length := by
  rw [pad_enc_length, thin_enc_length]
  simp only [padInst]
  have h4 : padDim x.D ≤ 4 * x.D := padDim_le_four_mul x.D x.hD.1
  nlinarith

lemma wrBudget_add {C1 C2 T1 T2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) :
    wrBudget C1 T1 + wrBudget C2 T2 ≤ wrBudget (C1 + C2 + 1) (T1 + T2) := by
  unfold wrBudget
  have h1 : (Nat.floor (C1 * T1 + C1) : ℝ) ≤ C1 * T1 + C1 := Nat.floor_le (by positivity)
  have h2 : (Nat.floor (C2 * T2 + C2) : ℝ) ≤ C2 * T2 + C2 := Nat.floor_le (by positivity)
  have h3 : ((Nat.floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1)) : ℕ) : ℝ) ≥
      (C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1) - 1 := by
    have := Nat.sub_one_lt_floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1))
    linarith
  have hmain : ((Nat.floor (C1 * T1 + C1) + Nat.floor (C2 * T2 + C2) : ℕ) : ℝ) ≤
      ((Nat.floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1)) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hmain

/-- A halted run stays within any larger budget. -/
lemma RunsWithin.mono' {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ}
    {out : List ℕ} (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k]
      ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

lemma log_two_four_mul (m : ℕ) (hm : m ≠ 0) : Nat.log 2 (4 * m) = Nat.log 2 m + 2 := by
  rw [show 4 * m = (2 * m) * 2 by ring]
  rw [Nat.log_mul_base (by norm_num) (by positivity)]
  rw [show 2 * m = m * 2 by ring]
  rw [Nat.log_mul_base (by norm_num) hm]

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : ThinInst ε K), 2 ≤ x.D → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ out : List ℕ,
          RunsWithin A.prog w (x.enc) (wrBudget C (recursionWork c y x.N x.D x.pairs.length)) out ∧
          (ThinProd ε K).Correct x out := by
  intro K
  obtain ⟨A1, C1, hC1, hWF1, h1⟩ :=
    thin_prod_offline_algorithm_recursion_pad ε hε K
  obtain ⟨A2, C2, hC2, hWF2, h2⟩ :=
    thin_prod_offline_algorithm_recursion_padded ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε K
  refine ⟨⟨A1.prog ++ relocProg A1.prog.length A2.prog, max A1.wc (3 * A2.wc + 2)⟩,
    C1 + C2 + 1, by positivity, wfProg_append_reloc hWF1 hWF2, ?_⟩
  intro x hD w hw
  have hw1 : WROK A1.wc (x.enc) w := by
    obtain ⟨hL, hfit⟩ := hw
    refine ⟨?_, hfit⟩
    have hle : A1.wc + 1 ≤ max A1.wc (3 * A2.wc + 2) + 1 := by omega
    exact le_trans (Nat.mul_le_mul_right _ hle) hL
  obtain ⟨t, out1, ht, hthrough, hout1, hfit1⟩ := h1 x hD w hw1
  set s1 : WRCfg := (wrStep A1.prog w (fun _ => 0))^[t] (wrInit w (x.enc)) with hs1
  have hpc1 : s1.pc = A1.prog.length := hthrough.1
  have hout1' : wrOutput s1 = out1 := hthrough.2.2
  have hlen1 : s1.reg 0 = out1.length := by
    rw [← hout1', wrOutput_length]
  have hready : ReadyInput A2.wc w (padInst x).enc { s1 with pc := 0 } := by
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · -- word size
      have hL : (max A1.wc (3 * A2.wc + 2) + 1) * (Nat.log 2 (x.enc.length + 1) + 1) ≤ w := hw.1
      have hwc : 3 * (A2.wc + 1) ≤ max A1.wc (3 * A2.wc + 2) + 1 := by
        have : A2.wc + 1 ≤ 3 * A2.wc + 2 := by omega
        omega
      have hlen : (padInst x).enc.length ≤ 4 * x.enc.length := padInst_enc_length x
      have hlog : Nat.log 2 ((padInst x).enc.length + 1) ≤ Nat.log 2 (x.enc.length + 1) + 2 := by
        have h1 : (padInst x).enc.length + 1 ≤ 4 * (x.enc.length + 1) := by omega
        calc Nat.log 2 ((padInst x).enc.length + 1)
            ≤ Nat.log 2 (4 * (x.enc.length + 1)) := Nat.log_mono_right h1
          _ = Nat.log 2 (x.enc.length + 1) + 2 :=
              log_two_four_mul (x.enc.length + 1) (by omega)
      have hstep : (A2.wc + 1) * (Nat.log 2 ((padInst x).enc.length + 1) + 1)
          ≤ 3 * (A2.wc + 1) * (Nat.log 2 (x.enc.length + 1) + 1) := by
        have hmul : (A2.wc + 1) * (Nat.log 2 ((padInst x).enc.length + 1) + 1)
            ≤ (A2.wc + 1) * (Nat.log 2 (x.enc.length + 1) + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : Nat.log 2 (x.enc.length + 1) + 3
            ≤ 3 * (Nat.log 2 (x.enc.length + 1) + 1) := by omega
        calc (A2.wc + 1) * (Nat.log 2 ((padInst x).enc.length + 1) + 1)
            ≤ (A2.wc + 1) * (Nat.log 2 (x.enc.length + 1) + 3) := hmul
          _ ≤ (A2.wc + 1) * (3 * (Nat.log 2 (x.enc.length + 1) + 1)) :=
              Nat.mul_le_mul_left _ h3
          _ = 3 * (A2.wc + 1) * (Nat.log 2 (x.enc.length + 1) + 1) := by ring
      exact le_trans hstep (le_trans (Nat.mul_le_mul_right _ hwc) hL)
    · -- register 0 holds the length
      show s1.reg 0 = (padInst x).enc.length
      rw [hlen1, hout1]
    · -- the input is in memory
      intro a ha
      show s1.mem a = (padInst x).enc.getD a 0
      rw [← hout1] at ha ⊢
      have ha' : a < (wrOutput s1).length := by rw [hout1']; exact ha
      rw [← hout1']
      exact wrOutput_getD s1 ha'
    · -- the input words fit
      intro a ha
      show s1.mem a < 2 ^ w
      rw [← hout1] at ha
      have ha' : a < (wrOutput s1).length := by rw [hout1']; exact ha
      have hmem : s1.mem a = out1.getD a 0 := by
        rw [← hout1']
        exact wrOutput_getD s1 ha'
      rw [hmem]
      rw [List.getD_eq_getElem _ _ ha]
      exact hfit1 _ (List.getElem_mem ha)
  obtain ⟨out2, hrun2, hcorr2⟩ := h2 (padInst x) w { s1 with pc := 0 } hready
  have hplace := runsFrom_place A1.prog [] A2.prog A1.prog.length w (by rfl) hWF2
    { s1 with pc := 0 } (wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
      2 * encodingOps c (padInst x).N (padInst x).D +
      2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)) out2
    (by simpa using wf_length_pos hWF2) hrun2
  have hplace' : RunsFrom (A1.prog ++ relocProg A1.prog.length A2.prog) w s1
      (wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
        2 * encodingOps c (padInst x).N (padInst x).D +
        2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)) out2 := by
    have hstart : ({ { s1 with pc := 0 } with pc := A1.prog.length + 0 } : WRCfg) = s1 := by
      rw [Nat.add_zero]
      rw [← hpc1]
    rw [hstart] at hplace
    simpa using hplace
  have hno : ∀ (i : ℕ) (ins : WRInstr), A1.prog[i]? = some ins → ins ≠ .halt := hWF1.2
  have hcomp : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t]
      (wrInit w (x.enc)) = s1 := by
    rw [runs_append_of_lt hno t (fun j hj => hthrough.2.1 j hj)]
  have hT2 : 0 ≤ 4 * leafOps c y (padInst x).N (padInst x).D +
      2 * encodingOps c (padInst x).N (padInst x).D +
      2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length := by
    unfold leafOps encodingOps setupOps
    positivity
  have hT1 : 0 ≤ scanOps x.N x.D x.pairs.length := by
    unfold scanOps
    positivity
  have hrun : RunsWithin (A1.prog ++ relocProg A1.prog.length A2.prog) w (x.enc)
      (t + wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
        2 * encodingOps c (padInst x).N (padInst x).D +
        2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)) out2 := by
    constructor
    · have heq : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t +
          wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
            2 * encodingOps c (padInst x).N (padInst x).D +
            2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)]
          (wrInit w (x.enc)) =
          (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[
            wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
              2 * encodingOps c (padInst x).N (padInst x).D +
              2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)] s1 := by
        rw [Nat.add_comm t, Function.iterate_add_apply, hcomp]
      rw [heq]
      exact hplace'.1
    · have heq : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t +
          wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
            2 * encodingOps c (padInst x).N (padInst x).D +
            2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)]
          (wrInit w (x.enc)) =
          (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[
            wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
              2 * encodingOps c (padInst x).N (padInst x).D +
              2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length)] s1 := by
        rw [Nat.add_comm t, Function.iterate_add_apply, hcomp]
      rw [heq]
      exact hplace'.2
  have hT2eq : 4 * leafOps c y (padInst x).N (padInst x).D +
      2 * encodingOps c (padInst x).N (padInst x).D +
      2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length =
      4 * leafOps c y x.N x.D + 2 * encodingOps c x.N x.D +
      2 * setupOps c x.N x.D x.pairs.length := by
    simp only [padInst]
    rw [leafOps_padDim c y x.N x.D x.hD.1, encodingOps_padDim c x.N x.D x.hD.1,
      setupOps_padDim c x.N x.D x.pairs.length x.hD.1]
  have hbudget : t + wrBudget C2 (4 * leafOps c y (padInst x).N (padInst x).D +
      2 * encodingOps c (padInst x).N (padInst x).D +
      2 * setupOps c (padInst x).N (padInst x).D (padInst x).pairs.length) ≤
      wrBudget (C1 + C2 + 1) (recursionWork c y x.N x.D x.pairs.length) := by
    rw [hT2eq]
    have hT2' : 0 ≤ 4 * leafOps c y x.N x.D + 2 * encodingOps c x.N x.D +
        2 * setupOps c x.N x.D x.pairs.length := by
      rw [← hT2eq]
      exact hT2
    have hb := wrBudget_add (le_of_lt hC1) (le_of_lt hC2) hT1 hT2'
    have hsum : scanOps x.N x.D x.pairs.length +
        (4 * leafOps c y x.N x.D + 2 * encodingOps c x.N x.D +
          2 * setupOps c x.N x.D x.pairs.length) =
        recursionWork c y x.N x.D x.pairs.length := by
      unfold recursionWork
      ring
    rw [← hsum]
    exact le_trans (Nat.add_le_add_right ht _) hb
  refine ⟨out2, RunsWithin.mono' hrun hbudget, ?_⟩
  simp only [PadProd, ThinProd] at hcorr2 ⊢
  rw [hcorr2]
  apply List.map_congr_left
  intro p hp
  show wrInt ((padInst x).prod p.1 p.2) = wrInt (x.prod p.1 p.2)
  rw [padInst_prod]
