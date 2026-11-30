-- Prove2me | Definitions.hex_74.hex_26.Def_HSK784_U6
-- name    : HSK784_U6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:43:26.050527+00:00
-- url     : https://prove2.me/theorems/7426ff94-c8a9-5c11-82c9-814fe632eaf7
-- title:
--   d-Hitting Set element kernel: proof library unit U6
-- statement:
--   Library unit `HSK784_U6` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_7e.hex_fa.Def_HSK784_U4
import Definitions.hex_a7.hex_8b.Def_HSK784_U0
import Definitions.hex_bd.hex_39.Def_HSK784_U5
import Definitions.hex_23.hex_6a.Def_HSK784_U3
import Definitions.hex_67.hex_67.Def_HSK784_U1
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership

section
open Turing
namespace HSK.RAM
open TimeSpaceMA
section Sim
variable {kk : ℕ} {State : Type} [Fintype State] [DecidableEq State]
def initT : List ℕ → Cmd
  | [] => .skip
  | i :: l => .seq (.op (.const (80 + 5 * i) 0)) (.seq (.op (.const (81 + 5 * i) 0)) (initT l))
noncomputable def initCmd (tm : Turing.MultiTapeTM kk Bool State) : Cmd :=
  .seq (.op (.const 64 1)) (.seq (.op (.const 65 1))
    (.seq (.op (.const 66 (Fintype.equivFin State tm.q₀).val)) (.seq (.op (.const 68 1))
      (.seq (.op (.const 4 0)) (.seq (.op (.const 72 kk)) (.seq (.op (.add 69 3 72))
        (initT (List.range kk))))))))
noncomputable def bodyCmd (tm : Turing.MultiTapeTM kk Bool State) : Cmd :=
  .seq isymCmd (.seq (addrAll kk (List.range kk)) (.seq (.op (.add 73 66 0))
    (chain (leafG tm (leafCmd kk)) 0 (Fintype.card State))))
noncomputable def simCmdF (tm : Turing.MultiTapeTM kk Bool State) : Cmd :=
  .seq (initCmd tm) (.loop 65 0 (bodyCmd tm))
open Classical in
noncomputable def simCmd (tm : Turing.MultiTapeTM kk Bool State) : Cmd :=
  if h : Nonempty (Fintype State) then @simCmdF kk State h.some tm else .skip
theorem simCmd_eq (tm : Turing.MultiTapeTM kk Bool State) : simCmd tm = simCmdF tm := by
  unfold simCmd
  rw [dif_pos ⟨inferInstance⟩]
  congr
  exact Subsingleton.elim _ _
noncomputable def simRegs (_tm : Turing.MultiTapeTM kk Bool State) : ℕ := 16 + 5 * kk
theorem rep_wf (c : Cmd) (hc : c.WF) : ∀ n, (rep n c).WF := by
  intro n; induction n with
  | zero => trivial
  | succ n ih => exact ⟨hc, ih⟩
theorem addrAll_wf (kk : ℕ) : ∀ l, (addrAll kk l).WF := by
  intro l; induction l with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_, ih⟩
    have hr := rep_wf (Cmd.op (Instr.add (82 + 5 * i) (82 + 5 * i) (84 + 5 * i)))
      (by simp [Cmd.WF, Straight]) (kk + 1)
    simp [addrCmd, Cmd.WF, Straight, hr]
theorem chain_wf (g : ℕ → Cmd) (hg : ∀ c, (g c).WF) : ∀ r c, (chain g c r).WF := by
  intro r; induction r with
  | zero => intro c; trivial
  | succ r ih => intro c; exact ⟨hg c, trivial, ih (c + 1)⟩
theorem disp3_wf (r : ℕ) (f : Option Bool → Cmd) (hf : ∀ o, (f o).WF) : (disp3 r f).WF :=
  ⟨hf none, hf (some false), hf (some true)⟩
theorem dispW_wf (g : (Fin kk → Option Bool) → Cmd) (hg : ∀ w, (g w).WF) :
    ∀ l acc, (dispW g l acc).WF := by
  intro l; induction l with
  | nil => intro acc; exact hg acc
  | cons i l ih => intro acc; exact disp3_wf _ _ (fun o => ih _)
theorem leafCmd_wf (a : Action kk Bool State) : (leafCmd kk a).WF := by
  have ht : ∀ l, (tapesCmd a l).WF := by
    intro l; induction l with
    | nil => trivial
    | cons i l ih =>
      refine ⟨⟨?_, ?_⟩, ih⟩
      · cases (a.workTapes i).1 <;> simp [wrCmd, Cmd.WF, Straight]
      · cases (a.workTapes i).2 <;> simp [mvCmd, Cmd.WF, Straight]
  refine ⟨ht _, ?_, ?_, ?_⟩
  · cases a.inputTape <;> simp [inCmd, Cmd.WF, Straight]
  · cases a.output <;> simp [outCmd, Cmd.WF, Straight]
  · cases a.state <;> simp [stCmd, Cmd.WF, Straight]
theorem initT_wf : ∀ l, (initT l).WF := by
  intro l; induction l with
  | nil => trivial
  | cons i l ih => exact ⟨trivial, trivial, ih⟩
theorem simCmd_wf (tm : Turing.MultiTapeTM kk Bool State) : (simCmd tm).WF := by
  rw [simCmd_eq]
  refine ⟨?_, ?_⟩
  · simp [initCmd, Cmd.WF, Straight, initT_wf]
  refine ⟨?_, addrAll_wf kk _, ?_, ?_⟩
  · simp [isymCmd, Cmd.WF, Straight]
  · simp [Cmd.WF, Straight]
  refine chain_wf _ (fun c => ?_) _ _
  unfold leafG
  split
  · exact disp3_wf _ _ (fun o => dispW_wf _ (fun w => leafCmd_wf _) _ _)
  · trivial
theorem step_spec (tm : Turing.MultiTapeTM kk Bool State) {u : List Bool} {IB TB B V : ℕ}
    {τ : ℕ → Bool} {J : ℕ} {cfg : Cfg kk Bool State u} {s : St} (hL : Lay kk u IB TB)
    (h : Rel u IB TB cfg s) {q : State} (hq : cfg.state = some q)
    (hB : ∀ i, -(B : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ B)
    (hO : cfg.output.length ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) + Fintype.card State ≤ V) :
    ∃ t, EW τ J V (bodyCmd tm) s t ∧ Rel u IB TB (tm.step cfg) t := by
  have hL' := hL
  obtain ⟨hL1, hL2⟩ := hL'
  obtain ⟨s1, e1, h170, hf1⟩ := isym_spec (τ := τ) (J := J) (V := V) hL h (by omega)
  have hr1 : Rel u IB TB cfg s1 := Rel.frame hL h (fun a ha => hf1 a
    (by unfold Free at ha; omega) (by unfold Free at ha; omega))
  obtain ⟨s2, e2, hA2, hf2⟩ := addrAll_spec (τ := τ) (J := J) (V := V) hL hB (by omega)
    (List.range kk) (fun i hi => List.mem_range.mp hi) s1 hr1
  have hr2 : Rel u IB TB cfg s2 := Rel.frame hL hr1 (fun a ha => hf2 a
    (by unfold Free at ha; omega) (fun i hi => by
      have := List.mem_range.mp hi; unfold Free at ha
      refine ⟨?_, ?_, ?_⟩ <;> omega))
  have h270 : s2.mem 70 = symCode cfg.inputSymbol := by
    rw [hf2 70 (by omega) (fun i _ => ⟨by omega, by omega, by omega⟩)]; exact h170
  have hq' := (Fintype.equivFin State q).isLt
  have e3 := EW.add (τ := τ) (J := J) (V := V) s2 (d := 73) (a := 66) (b := 0) (by omega)
    (by omega) (by omega) (by rw [hr2.st q hq, hr2.m0]; omega)
  have hr3 : Rel u IB TB cfg (upd s2 73 (s2.mem 66 + s2.mem 0)) :=
    Rel.frame hL hr2 (fun a ha => upd_ne _ _ (by unfold Free at ha; omega))
  obtain ⟨t, et, _, hP⟩ := dispatch_spec (τ := τ) (J := J) (V := V) tm (leafCmd kk) q
    cfg.inputSymbol cfg.workTapeSymbols (fun t => Rel u IB TB (tm.step cfg) t)
    (upd s2 73 (s2.mem 66 + s2.mem 0)) (by rw [upd_eq, hr2.st q hq, hr2.m0]; rfl)
    (by rw [upd_ne _ _ (by omega)]; exact h270)
    (fun i => by rw [upd_ne _ _ (by omega)]; exact (hA2 i (List.mem_range.mpr i.isLt)).2)
    hr3.m0 hr3.one (by omega) (by
      intro s' h73 hf'
      have hs' : Rel u IB TB cfg s' := Rel.frame hL hr3 (fun a ha => hf' a
        (by unfold Free at ha; omega))
      have hA' : ∀ i : Fin kk, s'.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i) := by
        intro i
        rw [hf' _ (by omega), upd_ne _ _ (by omega)]
        exact (hA2 i (List.mem_range.mpr i.isLt)).1
      obtain ⟨t, et, ht0, htr⟩ := leaf_spec (τ := τ) (J := J) (V := V)
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) hL hs' hA' (by rw [hq]; simp) hB hO hV
      exact ⟨t, et, ht0, by rw [Turing.MultiTapeTM.step_of_state hq]; exact htr⟩)
  exact ⟨t, EW.seq e1 (EW.seq e2 (EW.seq e3 et)), hP⟩
theorem run_bounds (tm : Turing.MultiTapeTM kk Bool State) (u : List Bool) :
    ∀ t : ℕ, ∀ i, -(t : ℤ) ≤ (tm.runFrom (tm.initCfg u) t).workTapePos i ∧
      (tm.runFrom (tm.initCfg u) t).workTapePos i ≤ t := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [Turing.MultiTapeTM.runFrom, Turing.MultiTapeNTM.initCfg]
  | succ t ih =>
    intro i
    rw [Turing.MultiTapeTM.runFrom_succ]
    have hi := ih i
    cases hq : (tm.runFrom (tm.initCfg u) t).state with
    | none => rw [Turing.MultiTapeTM.step_of_halt hq]; push_cast; omega
    | some q =>
      rw [Turing.MultiTapeTM.step_workTapePos_of_state hq]
      have hc0 : ((SignType.zero : SignType) : ℤ) = 0 := rfl
      have hc1 : ((SignType.pos : SignType) : ℤ) = 1 := rfl
      have hcm : ((SignType.neg : SignType) : ℤ) = -1 := rfl
      push_cast
      cases ((tm.tr q (tm.runFrom (tm.initCfg u) t).inputSymbol
          (tm.runFrom (tm.initCfg u) t).workTapeSymbols).workTapes i).2 with
      | zero => rw [hc0]; omega
      | pos => rw [hc1]; omega
      | neg => rw [hcm]; omega
theorem run_out_le (tm : Turing.MultiTapeTM kk Bool State) (u : List Bool) (t : ℕ) :
    (tm.runFrom (tm.initCfg u) t).output.length ≤ t := by
  have := Turing.MultiTapeTM.length_output_runFrom_le tm (tm.initCfg u) t
  simpa [Turing.MultiTapeNTM.initCfg] using this
theorem initT_spec {τ : ℕ → Bool} {J V : ℕ} (hV : 100 + 5 * kk ≤ V) :
    ∀ l : List ℕ, (∀ i ∈ l, i < kk) → ∀ s : St, ∃ t, EW τ J V (initT l) s t ∧
      (∀ i ∈ l, t.mem (80 + 5 * i) = 0 ∧ t.mem (81 + 5 * i) = 0) ∧
      ∀ x, (∀ i ∈ l, x ≠ 80 + 5 * i ∧ x ≠ 81 + 5 * i) → t.mem x = s.mem x := by
  intro l
  induction l with
  | nil => intro _ s; exact ⟨s, EW.skip s, by simp, fun _ _ => rfl⟩
  | cons i l ih =>
    intro hl s
    have hik : i < kk := hl i (by simp)
    have e1 := EW.const (τ := τ) (J := J) (V := V) s (d := 80 + 5 * i) (c := 0) (by omega)
      (by omega)
    have e2 := EW.const (τ := τ) (J := J) (V := V) (upd s (80 + 5 * i) 0) (d := 81 + 5 * i)
      (c := 0) (by omega) (by omega)
    obtain ⟨t, et, h1, h2⟩ := ih (fun j hj => hl j (by simp [hj]))
      (upd (upd s (80 + 5 * i) 0) (81 + 5 * i) 0)
    refine ⟨t, EW.seq e1 (EW.seq e2 et), ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · subst hj
        by_cases hjl : j ∈ l
        · exact h1 j hjl
        · have hne : ∀ a ∈ l, a ≠ j := fun a ha he => hjl (he ▸ ha)
          refine ⟨?_, ?_⟩
          · rw [h2 _ (fun a ha => ⟨by have := hne a ha; omega, by omega⟩), upd_ne _ _ (by omega),
              upd_eq]
          · rw [h2 _ (fun a ha => ⟨by omega, by have := hne a ha; omega⟩), upd_eq]
      · exact h1 j hj
    · intro x hx
      have := hx i (by simp)
      rw [h2 x (fun j hj => hx j (by simp [hj])), upd_ne _ _ this.2, upd_ne _ _ this.1]
theorem init_spec (tm : Turing.MultiTapeTM kk Bool State) {u : List Bool} {IB TB V : ℕ}
    {τ : ℕ → Bool} {J : ℕ} {s : St} (hL : Lay kk u IB TB) (h0 : s.mem 0 = 0)
    (h1 : s.mem 1 = IB) (h2 : s.mem 2 = u.length) (h3 : s.mem 3 = TB)
    (hin : ∀ j < u.length, s.mem (IB + j) = (u[j]!).toNat) (hz : ∀ a, TB ≤ a → s.mem a = 0)
    (hV : TB + 100 + 5 * kk + Fintype.card State ≤ V) :
    ∃ t, EW τ J V (initCmd tm) s t ∧ Rel u IB TB (tm.initCfg u) t := by
  obtain ⟨hL1, hL2⟩ := hL
  have hq := (Fintype.equivFin State tm.q₀).isLt
  have e1 := EW.const (τ := τ) (J := J) (V := V) s (d := 64) (c := 1) (by omega) (by omega)
  set s1 := upd s 64 1 with hs1
  have e2 := EW.const (τ := τ) (J := J) (V := V) s1 (d := 65) (c := 1) (by omega) (by omega)
  set s2 := upd s1 65 1 with hs2
  have e3 := EW.const (τ := τ) (J := J) (V := V) s2 (d := 66)
    (c := (Fintype.equivFin State tm.q₀).val) (by omega) (by omega)
  set s3 := upd s2 66 (Fintype.equivFin State tm.q₀).val with hs3
  have e4 := EW.const (τ := τ) (J := J) (V := V) s3 (d := 68) (c := 1) (by omega) (by omega)
  set s4 := upd s3 68 1 with hs4
  have e5 := EW.const (τ := τ) (J := J) (V := V) s4 (d := 4) (c := 0) (by omega) (by omega)
  set s5 := upd s4 4 0 with hs5
  have e6 := EW.const (τ := τ) (J := J) (V := V) s5 (d := 72) (c := kk) (by omega) (by omega)
  set s6 := upd s5 72 kk with hs6
  have h63 : s6.mem 3 + s6.mem 72 = TB + kk := by
    simp only [hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp [h3]
  have e7 := EW.add (τ := τ) (J := J) (V := V) s6 (d := 69) (a := 3) (b := 72) (by omega)
    (by omega) (by omega) (by rw [h63]; omega)
  rw [h63] at e7
  set s7 := upd s6 69 (TB + kk) with hs7
  obtain ⟨t, e8, hpn, hfr⟩ := initT_spec (τ := τ) (J := J) (V := V) (kk := kk) (by omega)
    (List.range kk) (fun i hi => List.mem_range.mp hi) s7
  have hval : ∀ x, ¬ (80 ≤ x ∧ x < 80 + 5 * kk) → t.mem x = s7.mem x := fun x hx =>
    hfr x (fun i hi => by have := List.mem_range.mp hi; constructor <;> omega)
  have hbig : ∀ x, 80 + 5 * kk ≤ x → t.mem x = s.mem x := by
    intro x hx
    rw [hval x (by omega)]
    simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]
    split_ifs <;> first | omega | rfl
  have hsm : ∀ x, x < 80 → t.mem x = s7.mem x := fun x hx => hval x (by omega)
  refine ⟨t, EW.seq e1 (EW.seq e2 (EW.seq e3 (EW.seq e4 (EW.seq e5 (EW.seq e6
    (EW.seq e7 e8)))))), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsm 0 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp [h0]
  · rw [hsm 1 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp [h1]
  · rw [hsm 2 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp [h2]
  · rw [hsm 3 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp [h3]
  · intro j hj; rw [hbig _ (by omega)]; exact hin j hj
  · rw [hsm 64 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp
  · rw [hsm 65 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]
    simp [Turing.MultiTapeNTM.initCfg]
  · intro q hq'
    simp [Turing.MultiTapeNTM.initCfg] at hq'
    subst hq'
    rw [hsm 66 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]; simp
  · rw [hsm 68 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]
    simp [Turing.MultiTapeNTM.initCfg]
  · rw [hsm 4 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]
    simp [Turing.MultiTapeNTM.initCfg]
  · rw [hsm 69 (by omega)]; simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, upd_mem]
    simp [Turing.MultiTapeNTM.initCfg, outA]
  · intro i; rw [(hpn i.val (List.mem_range.mpr i.isLt)).1]
    simp [Turing.MultiTapeNTM.initCfg]
  · intro i; rw [(hpn i.val (List.mem_range.mpr i.isLt)).2]
    simp [Turing.MultiTapeNTM.initCfg]
  · intro i p
    rw [hbig _ (by unfold cellA; omega), hz _ (by unfold cellA; omega)]
    simp [Turing.MultiTapeNTM.initCfg, symCode]
  · intro j hj; simp [Turing.MultiTapeNTM.initCfg] at hj
theorem loop_spec (tm : Turing.MultiTapeTM kk Bool State) {u : List Bool} {IB TB V : ℕ}
    (hL : Lay kk u IB TB) (T₀ : ℕ) (τ : ℕ → Bool) (J : ℕ)
    (hT : (tm.runFrom (tm.initCfg u) T₀).state = none)
    (hrun : ∀ t < T₀, (tm.runFrom (tm.initCfg u) t).state ≠ none)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * T₀ + 4) + Fintype.card State ≤ V) :
    ∀ (m t : ℕ) (s : St), t + m = T₀ → Rel u IB TB (tm.runFrom (tm.initCfg u) t) s →
      ∃ s' k, Exec τ J (.loop 65 0 (bodyCmd tm)) s s' k ∧
        k ≤ (m + 1) * (((bodyCmd tm).wt + 2) * cu J V) ∧
        Rel u IB TB (tm.runFrom (tm.initCfg u) T₀) s' := by
  intro m
  induction m with
  | zero =>
    intro t s ht h
    have htT : t = T₀ := by omega
    subst htT
    have h65 : s.mem 65 = 0 := by rw [h.run, if_pos hT]
    refine ⟨s, _, Exec.loopE (by rw [h65, h.m0]), ?_, h⟩
    have hj := jc_le (J := J) (V := V) (s := s) (x := 65) (y := 0) (by omega) (by omega)
      (by omega) (by rw [h.m0]; omega)
    have : cu J V ≤ ((bodyCmd tm).wt + 2) * cu J V := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | succ m ih =>
    intro t s ht h
    have htl : t < T₀ := by omega
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hrun t htl)
    have h65 : s.mem 65 = 1 := by rw [h.run, if_neg (hrun t htl)]
    have hb := run_bounds tm u t
    obtain ⟨s1, ⟨k1, e1, hk1⟩, hr1⟩ := step_spec (τ := τ) (J := J) (V := V) (B := T₀) tm hL h hq
      (fun i => ⟨by have := (hb i).1; omega, by have := (hb i).2; omega⟩)
      (by have := run_out_le tm u t; omega) hV
    rw [← Turing.MultiTapeTM.runFrom_succ] at hr1
    obtain ⟨s', k2, e2, hk2, hr'⟩ := ih (t + 1) s1 (by omega) hr1
    refine ⟨s', _, Exec.loopI (by rw [h65, h.m0]; omega) e1 e2, ?_, hr'⟩
    have hj := jc_le (J := J) (V := V) (s := s) (x := 65) (y := 0) (by omega) (by omega)
      (by omega) (by rw [h.m0]; omega)
    have hj' := jc_le (J := J) (V := V) (s := s1) (x := 0) (y := 0) (by omega) (by omega)
      (by rw [hr1.m0]; omega) (by rw [hr1.m0]; omega)
    have : (m + 1 + 1) * (((bodyCmd tm).wt + 2) * cu J V) =
        (m + 1) * (((bodyCmd tm).wt + 2) * cu J V) + (bodyCmd tm).wt * cu J V + 2 * cu J V := by
      ring
    omega
theorem sim_correct (tm : Turing.MultiTapeTM kk Bool State) : ∃ K : ℕ,
    ∀ (τ : ℕ → Bool) (J : ℕ) (u : List Bool) (T : ℕ) (s : St),
      (tm.runFrom (tm.initCfg u) T).state = none →
      64 + simRegs tm ≤ s.mem 1 →
      s.mem 0 = 0 → s.mem 2 = u.length → s.mem 1 + u.length < s.mem 3 →
      (∀ j < u.length, s.mem (s.mem 1 + j) = (u[j]!).toNat) →
      (∀ a, s.mem 3 ≤ a → s.mem a = 0) →
      ∃ t k, Exec τ J (simCmd tm) s t k ∧
        k ≤ K * (T + 1) * (Nat.size (s.mem 3) + Nat.size T + J + 1) ∧
        t.mem 0 = 0 ∧ t.mem 3 = s.mem 3 ∧
        t.mem 4 = (tm.runFrom (tm.initCfg u) T).output.length ∧
        ∀ j < (tm.runFrom (tm.initCfg u) T).output.length,
          t.mem (s.mem 3 + (kk + 1) * j + kk) =
            ((tm.runFrom (tm.initCfg u) T).output[j]!).toNat := by
  refine ⟨((initCmd tm).wt + (bodyCmd tm).wt + 2) *
    (7 * ((16 * kk + 210 + Fintype.card State).size + 2)), ?_⟩
  rw [simCmd_eq]
  intro τ J u T s hT hR h0 h2 hIB hin hz
  have hL : Lay kk u (s.mem 1) (s.mem 3) := ⟨by unfold simRegs at hR; omega, hIB⟩
  classical
  have hex : ∃ t, (tm.runFrom (tm.initCfg u) t).state = none := ⟨T, hT⟩
  have hT₀ := Nat.find_spec hex
  have hT₀le : Nat.find hex ≤ T := Nat.find_min' hex hT
  have hrun : ∀ t < Nat.find hex, (tm.runFrom (tm.initCfg u) t).state ≠ none :=
    fun t ht => Nat.find_min hex ht
  have heq : tm.runFrom (tm.initCfg u) T = tm.runFrom (tm.initCfg u) (Nat.find hex) :=
    Turing.MultiTapeTM.runFrom_eq_of_halt tm _ hT₀le hT₀
  generalize Nat.find hex = T₀ at hT₀ hT₀le hrun heq
  rw [heq]
  generalize hTB : s.mem 3 = TB at hL hz ⊢
  generalize hIBd : s.mem 1 = IB at hL hin
  set c := 16 * kk + 210 + Fintype.card State with hc
  set V := TB + 10 * kk + 200 + (kk + 1) * (2 * T₀ + 4) + Fintype.card State with hVdef
  obtain ⟨s1, ⟨k1, e1, hk1⟩, hr1⟩ := init_spec (τ := τ) (J := J) (V := V) tm hL h0 hIBd h2 hTB
    hin hz (by omega)
  obtain ⟨s', k2, e2, hk2, hr'⟩ := loop_spec (V := V) tm hL T₀ τ J hT₀ hrun le_rfl T₀ 0 s1 (by omega)
    (by simpa [Turing.MultiTapeTM.runFrom] using hr1)
  refine ⟨s', k1 + k2, Exec.seq e1 e2, ?_, hr'.m0, hr'.m3, hr'.out, ?_⟩
  · 
    have hVc : V ≤ c * (TB + T₀ + 1) := by
      have a1 : (2 * kk + 2) * T₀ ≤ c * T₀ := Nat.mul_le_mul_right _ (by omega)
      have a2 : (kk + 1) * (2 * T₀ + 4) = (2 * kk + 2) * T₀ + 4 * kk + 4 := by ring
      have a3 : c * (TB + T₀ + 1) = c * TB + c * T₀ + c := by ring
      have a4 : TB ≤ c * TB := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hVs := size_le_of_le hVc
    have hTs : T₀.size ≤ T.size := Nat.size_le_size hT₀le
    set X := TB.size + T.size + J + 1 with hX
    have hC : cu J V ≤ 7 * (c.size + 2) * X := by
      unfold cu
      have b1 : c.size + 1 ≤ (c.size + 1) * X := Nat.le_mul_of_pos_right _ (by omega)
      have b2 : (c.size + 2) * X = (c.size + 1) * X + X := by ring
      have b3 : 7 * (c.size + 2) * X = 7 * ((c.size + 2) * X) := by ring
      omega
    have h1 : k1 + k2 ≤ (T + 1) * ((initCmd tm).wt + ((bodyCmd tm).wt + 2)) * cu J V := by
      have d1 : (T₀ + 1) * (((bodyCmd tm).wt + 2) * cu J V) ≤
          (T + 1) * (((bodyCmd tm).wt + 2) * cu J V) := Nat.mul_le_mul_right _ (by omega)
      have d2 : (initCmd tm).wt * cu J V ≤ (T + 1) * ((initCmd tm).wt * cu J V) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have d3 : (T + 1) * ((initCmd tm).wt + ((bodyCmd tm).wt + 2)) * cu J V =
          (T + 1) * ((initCmd tm).wt * cu J V) + (T + 1) * (((bodyCmd tm).wt + 2) * cu J V) := by
        ring
      omega
    calc k1 + k2 ≤ (T + 1) * ((initCmd tm).wt + ((bodyCmd tm).wt + 2)) * cu J V := h1
      _ ≤ (T + 1) * ((initCmd tm).wt + ((bodyCmd tm).wt + 2)) * (7 * (c.size + 2) * X) :=
          Nat.mul_le_mul_left _ hC
      _ = ((initCmd tm).wt + (bodyCmd tm).wt + 2) * (7 * (c.size + 2)) * (T + 1) * X := by ring
  · intro j hj
    exact hr'.outc j hj
end Sim
end HSK.RAM

end

section
open HSElemKernel
open scoped ENNReal
namespace HSK
theorem out_decode (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (Φ : List (List (ℕ × Bool)))
    (hvar : ∀ cl ∈ Φ, ∀ l ∈ cl, l.1 < N) (hw : ∀ cl ∈ Φ, cl.length ≤ d) :
    ∃ I' : HSInstance, decodeInst (instCode (2 * N) N (pairSets N Φ)) = some I' ∧
      IsDHS d I' ∧ I'.n = 2 * N ∧ I'.k = N ∧ I'.S.card ≤ N + Φ.length ∧
      (IsYes I' ↔ satL Φ) :=
  EDec.out_decode d hd N Φ hvar hw
theorem phi_sound (d n1 k : ℕ) (S1 : List (List ℕ)) (coins : List Bool) (hS : goodL d S1)
    (hlt : ∀ A ∈ S1, ∀ x ∈ A, x < n1)
    (hsat : satL (phi ⟨(gpack S1).1.length, Nat.size n1, k⟩ coins (gpack S1).1 S1)) :
    yesL S1 k :=
  ES.sound_gen (gpack S1).1 (Nat.size n1) k S1 coins
    (fun A hA x hx => lt_trans (hlt A hA x hx) (Nat.lt_size_self n1)) hsat
theorem phi_complete (d n1 k : ℕ) (S1 : List (List ℕ)) (coins : List Bool) (hS : goodL d S1)
    (hlt : ∀ A ∈ S1, ∀ x ∈ A, x < n1) (Z : Finset ℕ) (hZk : Z.card ≤ k)
    (hZn : ∀ x ∈ Z, x < n1) (hZ : ∀ A ∈ S1, ∃ x ∈ A, x ∈ Z)
    (hsep : Sep coins k (Z.filter fun x => x ∉ (gpack S1).1)) :
    satL (phi ⟨(gpack S1).1.length, Nat.size n1, k⟩ coins (gpack S1).1 S1) :=
  EC.comp_gen (gpack S1).1 (EB.gpack_nodup S1 fun A hA => (hS.1 A hA).1) (Nat.size n1) k S1
    coins Z hZk hZ hsep
end HSK

end

section
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace HSK.PTA
def ddStep (acc : List ℕ) (a : ℕ) : List ℕ := if a ∈ acc then acc else a :: acc
theorem dedup_eq_foldl (l : List ℕ) : l.dedup = l.reverse.foldl ddStep [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ← ih]
    by_cases h : a ∈ l
    · rw [List.dedup_cons_of_mem h]; simp [ddStep, List.mem_dedup, h]
    · rw [List.dedup_cons_of_notMem h]; simp [ddStep, List.mem_dedup, h]
theorem ddStep_poly : ComputableTidilyInPolyTime
    (fun p : (List (List ℕ) × List ℕ) × ℕ => ddStep p.1.2 p.2)
    (encPair (encPair eS eL) encNat) eL := by
  unfold ddStep
  fun_prop
theorem relU_poly : ComputableTidilyInPolyTime (fun S : List (List ℕ) => S.flatten.dedup) eS eL := by
  have hlist : ComputableTidilyInPolyTime (fun S : List (List ℕ) => S.flatten.reverse) eS eL :=
    (listReverse encNat).comp' (flatten encNat)
  have h := foldlWithInput_of_bounded_growth (encIn := eS) (encB := eL) (encA := encNat)
    (encL := eL) (list := fun S : List (List ℕ) => S.flatten.reverse) (init := fun _ => [])
    (step := fun _ acc a => ddStep acc a) (const _)
    ⟨hlist, ddStep_poly, inferInstance, inferInstance⟩
    (growth := fun S => (eS S).length)
    ⟨PolyBounded.of_forall_le 1 1 (fun S => by simp), fun S acc a ha => by
      simp only [List.mem_reverse, List.mem_flatten] at ha
      obtain ⟨A, hA, haA⟩ := ha
      have h1 := lenL_mem encNat haA
      have h2 := lenL_mem eL hA
      unfold ddStep
      split_ifs
      · omega
      · rw [lenL_cons]; dsimp only [eL, eS] at *; omega⟩
  have heq : (fun S : List (List ℕ) => S.flatten.dedup) =
      fun S => S.flatten.reverse.foldl ddStep [] := funext fun S => dedup_eq_foldl _
  rw [heq]
  exact h
@[fun_prop]
theorem relU_poly' {γ : Type} {encIn : γ ↪ List Bool} {s : γ → List (List ℕ)}
    (hs : ComputableTidilyInPolyTime s encIn eS) :
    ComputableTidilyInPolyTime (fun x => (s x).flatten.dedup) encIn eL :=
  relU_poly.comp' hs
theorem relabel_poly : ComputableTidilyInPolyTime relabel eS (encPair eS encNat) := by
  have h1 : ComputableTidilyInPolyTime (fun S : List (List ℕ) =>
      S.map fun A => A.map fun x => S.flatten.dedup.idxOf x) eS eS := by
    refine mapWithInput id' ?_
    refine mapWithInput (snd _ _) ?_
    exact unary_to_binary.comp' (idxOfWithInput (relU_poly' ((fst _ _).comp' (fst _ _)))
      (snd _ _))
  have h2 : ComputableTidilyInPolyTime (fun S : List (List ℕ) => S.flatten.dedup.length) eS
      encNat :=
    unary_to_binary.comp' ((length_list encNat).comp' relU_poly)
  exact h1.prod h2
theorem gpStep_poly : ComputableTidilyInPolyTime
    (fun p : (List (List ℕ) × (List ℕ × ℕ)) × List ℕ => gpStep p.1.2 p.2)
    (encPair (encPair eS eSt) eL) eSt := by
  unfold gpStep
  fun_prop
theorem gpack_poly : ComputableTidilyInPolyTime gpack eS eSt := by
  unfold gpack
  exact foldlWithInput_of_bounded_growth (encIn := eS) (encB := eSt) (encA := eL)
    (encL := eS) (list := fun S : List (List ℕ) => S) (init := fun _ => (([] : List ℕ), 0))
    (step := fun _ st A => gpStep st A) (const _)
    ⟨id', gpStep_poly, inferInstance, inferInstance⟩
    (growth := fun S => (eS S).length)
    ⟨PolyBounded.of_forall_le 1 1 (fun S => by simp), fun S st A hA => by
      have h2 := lenL_mem eL hA
      unfold gpStep
      split_ifs
      · simp only [eSt, length_encPair, lenL_append]
        have := lenNat_succ st.2
        dsimp only [eL, eS, eSt] at *
        omega
      · omega⟩
def pstep (d : ℕ) (st : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  if st.1.isEmpty then st else
    (st.1.tail.drop (min st.1.tail.length (st.1.headD 0)),
      st.2 ++ [(st.1.tail.take (min st.1.tail.length (st.1.headD 0))).take d])
theorem pstep_nil (d : ℕ) (acc : List (List ℕ)) : pstep d ([], acc) = ([], acc) := rfl
theorem pstep_cons (d len : ℕ) (rest : List ℕ) (acc : List (List ℕ)) :
    pstep d (len :: rest, acc) = (rest.drop len, acc ++ [(rest.take len).take d]) := by
  simp only [pstep, List.isEmpty_cons, List.tail_cons, List.headD_cons]
  rcases le_total len rest.length with h | h
  · rw [min_eq_right h]; rfl
  · rw [min_eq_left h, List.take_of_length_le h, List.drop_of_length_le h, List.take_length,
      List.drop_length]
    rfl
theorem pstep_iter (d : ℕ) : ∀ (n : ℕ) (r : List ℕ) (acc : List (List ℕ)),
    ((pstep d)^[n] (r, acc)).2 = acc ++ (parseBlocks n r).map (List.take d)
  | 0, r, acc => by simp [parseBlocks]
  | n + 1, [], acc => by
      rw [Function.iterate_succ_apply, pstep_nil, pstep_iter d n [] acc]
      cases n <;> simp [parseBlocks]
  | n + 1, len :: rest, acc => by
      rw [Function.iterate_succ_apply, pstep_cons, pstep_iter d n]
      simp [parseBlocks]
theorem parseBlocks_min : ∀ (m n : ℕ) (r : List ℕ), r.length ≤ n →
    parseBlocks m r = parseBlocks (min m n) r
  | 0, n, r, _ => by simp [parseBlocks]
  | m + 1, n, [], _ => by
      rcases Nat.eq_zero_or_pos (min (m + 1) n) with h | h
      · rw [h]; rfl
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
        rw [hj]; rfl
  | m + 1, n, len :: rest, hn => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [show min (m + 1) (n' + 1) = min m n' + 1 by omega]
      simp only [parseBlocks]
      rw [parseBlocks_min m n' (rest.drop len) (by simp at hn ⊢; omega)]
theorem pstep_len (d : ℕ) (st : List ℕ × List (List ℕ)) :
    (encPair eL eS (pstep d st)).length ≤ (encPair eL eS st).length := by
  obtain ⟨r, acc⟩ := st
  cases r with
  | nil => rw [pstep_nil]
  | cons len rest =>
    rw [pstep_cons]
    simp only [length_encPair, lenL_append, lenL_cons]
    have h1 := lenL_append encNat (rest.take len) (rest.drop len)
    rw [List.take_append_drop] at h1
    have h2 := length_encList_sublist encNat (List.take_sublist d (rest.take len))
    simp only [encList_nil, List.length_nil]
    dsimp only [eL, eS] at *
    omega
theorem parse_poly (d : ℕ) : ComputableTidilyInPolyTime
    (fun L : List ℕ => (parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d)) eL eS := by
  have hstep : ComputableTidilyInPolyTime (fun p : List ℕ × (List ℕ × List (List ℕ)) =>
      pstep d p.2) (encPair eL (encPair eL eS)) (encPair eL eS) := by
    unfold pstep
    have hmin : ComputableTidilyInPolyTime (fun p : List ℕ × (List ℕ × List (List ℕ)) =>
        min p.2.1.tail.length (p.2.1.headD 0)) (encPair eL (encPair eL eS)) encUnary := by
      refine (ComputableInPolyTime.binary_min_unary' ?_ ?_).tidy
      · exact ((length_list encNat).comp' ((listTail encNat).comp'
          ((fst _ _).comp' (snd _ _)))).computableInPolyTime
      · exact (listHeadDWithInput 0 ((fst _ _).comp' (snd _ _))).computableInPolyTime
    refine ite' ((listIsEmpty' encNat).comp' ((fst _ _).comp' (snd _ _))) (snd _ _) ?_
    refine prod (listDropWithInput ((listTail encNat).comp' ((fst _ _).comp' (snd _ _))) hmin) ?_
    refine listAppend' ((snd _ _).comp' (snd _ _)) ?_
    refine cons' ?_ (const [])
    exact listTakeWithInput (listTakeWithInput ((listTail encNat).comp'
      ((fst _ _).comp' (snd _ _))) hmin) (const d)
  have hdrop : ComputableTidilyInPolyTime (fun L : List ℕ => L.drop 2) eL eL :=
    listDropWithInput id' (const 2)
  have hm : ComputableTidilyInPolyTime (fun L : List ℕ => L.getD 0 0) eL encNat :=
    (listGetD (encA := encNat) (encL := eL) 0).comp' (id'.prod (const (0 : ℕ)))
  have hcount : ComputableTidilyInPolyTime (fun L : List ℕ => min (L.drop 2).length (L.getD 0 0))
      eL encUnary :=
    (ComputableInPolyTime.binary_min_unary' ((length_list encNat).comp' hdrop).computableInPolyTime
      hm.computableInPolyTime).tidy
  have h := iterateWithInput_of_bounded_growth (encIn := eL) (encState := encPair eL eS)
    (count := fun L : List ℕ => min (L.drop 2).length (L.getD 0 0))
    (init := fun L => (L.drop 2, ([] : List (List ℕ)))) (step := fun _ st => pstep d st)
    hcount (hdrop.prod (const _)) hstep
    (growth := fun _ => 0) ⟨PolyBounded.of_forall_le 0 0 (fun _ => by simp),
      fun x st => by simpa using pstep_len d st⟩
  have h2 := (snd eL eS).comp' h
  have heq : (fun L : List ℕ => (parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d)) =
      fun L => ((pstep d)^[min (L.drop 2).length (L.getD 0 0)] (L.drop 2, [])).2 := by
    funext L
    rw [pstep_iter, List.nil_append, min_comm, ← parseBlocks_min _ _ _ le_rfl]
  rw [heq]
  exact h2
theorem pre_polytime (d : ℕ) : ComputableTidilyInPolyTime (preF d) (encList encNat) encPre := by
  have hk : ComputableTidilyInPolyTime (fun L : List ℕ => L.getD 1 0) eL encNat :=
    (listGetD (encA := encNat) (encL := eL) 0).comp' (id'.prod (const (1 : ℕ)))
  have hKS : ComputableTidilyInPolyTime (fun L : List ℕ => kernel d (L.getD 1 0)
      ((parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d))) eL eS :=
    (kernel_poly d).comp' (hk.prod (parse_poly d))
  have hR := relabel_poly.comp' hKS
  have h := hk.prod (((fst _ _).comp' hR).prod (((snd _ _).comp' hR).prod
    (gpack_poly.comp' ((fst _ _).comp' hR))))
  exact h
end HSK.PTA
namespace HSK
theorem pre_polytime (d : ℕ) : ComputableTidilyInPolyTime (preF d) (encList encNat) encPre :=
  PTA.pre_polytime d
end HSK

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.PTB
open ComputableTidilyInPolyTime
variable {γ : Type} {enc : γ ↪ List Bool}
theorem getBits_lt (coins : List Bool) (pos len : ℕ) : getBits coins pos len < 2 ^ len := by
  induction len with
  | zero => simp [getBits]
  | succ n ih =>
    unfold getBits at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hb : (coins.getD (pos + n) false).toNat ≤ 1 := Bool.toNat_le _
    have : (coins.getD (pos + n) false).toNat * 2 ^ n ≤ 2 ^ n := by
      calc _ ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hb
        _ = 2 ^ n := one_mul _
    rw [pow_succ]
    omega
theorem getBitsB {co : γ → List Bool} {pos len : γ → ℕ} (hco : PT co enc encBits)
    (hpos : PT pos enc encNat) (hlen : PT len enc encUnary) :
    PT (fun x => getBits (co x) (pos x) (len x)) enc encNat := by
  unfold getBits
  refine binary_sum.comp (mapWithInput (range.comp hlen) ?_)
  have hg : PT (fun p : γ × ℕ => (co p.1).getD (pos p.1 + p.2) false) (encPair enc encUnary)
      encBool :=
    listGetD_binary (encA := encBool) (encL := encBits) false (hco.comp hfst)
      (addB (hpos.comp hfst) (toBin hsnd))
  exact mulB (toBin (bool_toUnary.comp hg)) (twoPowB hsnd)
theorem hshU {co : γ → List Bool} {k v : γ → ℕ} (hco : PT co enc encBits)
    (hk : PT k enc encUnary) (hv : PT v enc encNat) :
    PT (fun x => hsh (co x) (k x) (v x)) enc encUnary := by
  refine binary_to_unary_bounded (bound := fun x => BB (k x)) ?_ (BBU hk) ?_
  · exact getBitsB hco (mulB hv (toBin (wdU hk))) (b1U hk)
  · intro x; exact (getBits_lt _ _ _).le
theorem gshU {co : γ → List Bool} {k r v : γ → ℕ} (hco : PT co enc encBits)
    (hk : PT k enc encUnary) (hr : PT r enc encUnary) (hv : PT v enc encNat) :
    PT (fun x => gsh (co x) (k x) (r x) (v x)) enc encUnary := by
  refine binary_to_unary_bounded (bound := fun x => QQ (k x)) ?_ (QQU hk) ?_
  · exact getBitsB hco (addB (addB (mulB hv (toBin (wdU hk))) (toBin (b1U hk)))
      (mulB (toBin hr) (toBin (qqU hk)))) (qqU hk)
  · intro x; exact (getBits_lt _ _ _).le
theorem prodLists_take_succ {α : Type} (L : List (List α)) (m : ℕ) :
    prodLists (L.take (m + 1)) = if L.isEmpty then [[]] else
      (L.headD []).flatMap (fun a => (prodLists (L.tail.take m)).map (a :: ·)) := by
  cases L with
  | nil => simp [prodLists]
  | cons o os => simp [prodLists]
theorem prodLists_take {α : Type} {encA : α ↪ List Bool} (m : ℕ) :
    ∀ {γ : Type} {enc : γ ↪ List Bool} {Lf : γ → List (List α)},
      PT Lf enc (encList (encList encA)) →
      PT (fun x => prodLists ((Lf x).take m)) enc (encList (encList encA)) := by
  induction m with
  | zero =>
    intro γ enc Lf _
    simp only [List.take_zero]
    exact const _
  | succ m ih =>
    intro γ enc Lf hL
    simp only [prodLists_take_succ]
    refine ite' ((listIsEmpty' (encList encA)).comp hL) (const _) ?_
    refine flatMapWithInput (listHeadDWithInput [] hL) ?_
    have hT : PT (fun p : γ × α => (Lf p.1).tail) (encPair enc encA) (encList (encList encA)) :=
      (listTail (encList encA)).comp (hL.comp (fst _ _))
    refine mapWithInput (ih hT) ?_
    exact cons' ((snd _ _).comp (fst _ _)) (snd _ _)
theorem hitCls_take_eq (y : Lay) (coins : List Bool) (X A : List ℕ) (d : ℕ) :
    hitCls y coins X (A.take d) =
      (prodLists ((((A.take d).filter fun x => decide (x ∉ X)).map (HSK.opts y coins)).take d)).map
        (((A.take d).filter fun x => decide (x ∈ X)).map (fun x => (X.idxOf x, true)) ++ ·) := by
  unfold hitCls
  dsimp only
  congr 2
  refine (List.take_of_length_le ?_).symm
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans ((List.length_take_le _ _))
namespace LayPT
variable {Y : γ → Lay} (h : LayPT Y enc)
include h
theorem opts {co : γ → List Bool} {v : γ → ℕ} (hco : PT co enc encBits) (hv : PT v enc encNat) :
    PT (fun x => HSK.opts (Y x) (co x) (v x)) enc encCl := by
  unfold HSK.opts
  dsimp only
  refine flatMapWithInput (range.comp h.t) ?_
  have h1 := h.comp (hfst (enc := enc))
  have hco1 := hco.comp (hfst (enc := enc))
  have hv1 := hv.comp (hfst (enc := enc))
  have hc := hshU hco1 h1.k hv1
  have hj := gshU hco1 h1.k hsnd hv1
  refine consC (litU (h1.vP hc hsnd hj (constU 0)) cT) ?_
  refine mapWithInput (range.comp h1.ell) ?_
  have h2 := h1.comp (hfst (enc := encPair enc encUnary))
  have hb : PT (fun p : (γ × ℕ) × ℕ => p.2) (encPair (encPair enc encUnary) encUnary)
      encUnary := hsnd
  have htb : PT (fun p : (γ × ℕ) × ℕ => (v p.1.1).testBit p.2)
      (encPair (encPair enc encUnary) encUnary) encBool := binary_testBit (hv1.comp hfst) hb
  exact litU (h2.vP (hc.comp hfst) (hsnd.comp hfst) (hj.comp hfst)
    (addU (addU (mulU (constU 2) hb) (constU 1)) (bool_toUnary.comp htb))) cT
theorem hitCls {co : γ → List Bool} {Xf Af : γ → List ℕ} (hco : PT co enc encBits)
    (hX : PT Xf enc (encList encNat)) (hA : PT Af enc (encList encNat)) (d : ℕ) :
    PT (fun x => HSK.hitCls (Y x) (co x) (Xf x) ((Af x).take d)) enc encCNF := by
  simp only [hitCls_take_eq]
  have hAt : PT (fun x => (Af x).take d) enc (encList encNat) := listTakeWithInput hA (constU d)
  have hfX : PT (fun p : γ × ℕ => Xf p.1) (encPair enc encNat) (encList encNat) :=
    hX.comp (fst _ _)
  have hmem : PT (fun p : γ × ℕ => decide (p.2 ∈ Xf p.1)) (encPair enc encNat) encBool :=
    decide_mem hfX (snd _ _)
  have hWL := filterWithInput (test := fun x a => decide (a ∉ Xf x)) hAt (decide_not hmem)
  have hXL : PT (fun x => ((Af x).take d |>.filter fun a => decide (a ∈ Xf x)).map
      (fun a => (Xf x |>.idxOf a, true))) enc encCl := by
    refine mapWithInput (filterWithInput (test := fun x a => decide (a ∈ Xf x)) hAt hmem) ?_
    exact litU (idxOfWithInput hfX (snd _ _)) cT
  have hO : PT (fun x => ((Af x).take d |>.filter fun a => decide (a ∉ Xf x)).map
      (HSK.opts (Y x) (co x))) enc encCNF := by
    refine mapWithInput hWL ?_
    exact (h.comp (fst _ _)).opts (hco.comp (fst _ _)) (snd _ _)
  refine mapWithInput (prodLists_take d hO) ?_
  exact listAppend' (hXL.comp (fst _ _)) (snd _ _)
end LayPT
end HSK.PTB

end

section
open HSElemKernel
open scoped ENNReal
namespace HSK
def Fc (d : ℕ) (coins : List Bool) (k : ℕ) (S0 : List (List ℕ)) : List ℕ :=
  let S1n := relabel (kernel d k S0)
  let S1 := S1n.1
  let n1 := S1n.2
  if n1 ≤ k then (if [] ∈ S1 then noCode else yesCode) else
  let Xp := gpack S1
  if k < Xp.2 then noCode else
  let y : Lay := ⟨Xp.1.length, Nat.size n1, k⟩
  instCode (2 * y.N) y.N (pairSets y.N (phi y coins Xp.1 S1))
theorem F_eq_Fc (d : ℕ) (coins : List Bool) (L : List ℕ) :
    F d coins L =
      Fc d coins (L.getD 1 0) ((parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d)) := rfl
theorem map_take_eq {d : ℕ} {S : List (List ℕ)} (h : goodL d S) : S.map (List.take d) = S := by
  conv_rhs => rw [← List.map_id S]
  exact List.map_congr_left (fun A hA => List.take_of_length_le (h.1 A hA).2)
section cases
variable {d k : ℕ} {S0 : List (List ℕ)} {coins : List Bool}
theorem Fc_c1 (h1 : (relabel (kernel d k S0)).2 ≤ k) (h2 : [] ∈ (relabel (kernel d k S0)).1) :
    Fc d coins k S0 = noCode := by
  simp only [Fc, h1, h2, ↓reduceIte]
theorem Fc_c2 (h1 : (relabel (kernel d k S0)).2 ≤ k) (h2 : [] ∉ (relabel (kernel d k S0)).1) :
    Fc d coins k S0 = yesCode := by
  simp only [Fc, h1, h2, ↓reduceIte]
theorem Fc_c3 (h1 : ¬ (relabel (kernel d k S0)).2 ≤ k)
    (h3 : k < (gpack (relabel (kernel d k S0)).1).2) :
    Fc d coins k S0 = noCode := by
  simp only [Fc, h1, h3, ↓reduceIte]
theorem Fc_c4 (h1 : ¬ (relabel (kernel d k S0)).2 ≤ k)
    (h3 : ¬ k < (gpack (relabel (kernel d k S0)).1).2) :
    Fc d coins k S0 =
      instCode (2 * (⟨(gpack (relabel (kernel d k S0)).1).1.length,
          Nat.size (relabel (kernel d k S0)).2, k⟩ : Lay).N)
        (⟨(gpack (relabel (kernel d k S0)).1).1.length, Nat.size (relabel (kernel d k S0)).2, k⟩ : Lay).N
        (pairSets (⟨(gpack (relabel (kernel d k S0)).1).1.length,
            Nat.size (relabel (kernel d k S0)).2, k⟩ : Lay).N
          (phi ⟨(gpack (relabel (kernel d k S0)).1).1.length, Nat.size (relabel (kernel d k S0)).2, k⟩
            coins (gpack (relabel (kernel d k S0)).1).1 (relabel (kernel d k S0)).1)) := by
  simp only [Fc, h1, h3, ↓reduceIte]
end cases
def noInst : HSInstance := ⟨0, ([∅] : List (Finset (Fin 0))).toFinset, 0⟩
def yesInst : HSInstance := ⟨0, ([] : List (Finset (Fin 0))).toFinset, 0⟩
theorem decode_noCode : decodeInst noCode = some noInst := by rfl
theorem decode_yesCode : decodeInst yesCode = some yesInst := by rfl
theorem noInst_dhs (d : ℕ) : IsDHS d noInst := by
  intro A _
  have h := Finset.card_le_univ A
  rw [Fintype.card_fin] at h
  have : noInst.n = 0 := rfl
  omega
theorem yesInst_dhs (d : ℕ) : IsDHS d yesInst := by
  intro A hA
  exact absurd (List.mem_toFinset.1 hA) (List.not_mem_nil)
theorem noInst_not_yes : ¬ IsYes noInst := by
  rintro ⟨Z, -, h⟩
  have := h ∅ (List.mem_toFinset.2 (List.mem_singleton_self _))
  simp at this
theorem yesInst_yes : IsYes yesInst :=
  ⟨∅, (Finset.card_empty).le.trans (Nat.zero_le _),
    fun _ hA => absurd (List.mem_toFinset.1 hA) (List.not_mem_nil)⟩
theorem noInst_card : noInst.S.card ≤ 1 := by simp [noInst]
theorem yesInst_card : yesInst.S.card ≤ 1 := by simp [yesInst]
theorem occ_le (d : ℕ) (S : List (List ℕ)) (h : ∀ A ∈ S, A.length ≤ d) :
    (S.map List.length).sum ≤ d * S.length := by
  induction S with
  | nil => simp
  | cons A S ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h A (by simp)
    have h2 := ih (fun B hB => h B (by simp [hB]))
    rw [Nat.mul_succ]
    omega
theorem wd_le (k : ℕ) : wd k ≤ (2 * Nat.size (k + 2) + 4) ^ 2 := by
  have hb : b1 k ≤ lam k := Nat.size_le_size (le_trans (Nat.div_le_self _ _) (by omega))
  have hq : qq k ≤ 2 * lam k + 8 := by
    unfold qq
    rw [Nat.size_le]
    have h1 : lam k < 2 ^ lam k := Nat.lt_two_pow_self
    have h2 : lam k ^ 2 < (2 ^ lam k) ^ 2 := Nat.pow_lt_pow_left h1 two_ne_zero
    rw [pow_add, show 2 * lam k = lam k * 2 by ring, pow_mul]
    omega
  have hl : lam k = Nat.size (k + 2) := rfl
  rw [← hl]
  unfold wd tt
  have : (b1 k + 1) * qq k ≤ (lam k + 1) * (2 * lam k + 8) := Nat.mul_le_mul (by omega) hq
  nlinarith
theorem logb_ge_one (k : ℕ) : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp
theorem one_le_bound2 (d k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    1 ≤ C * ((k : ℝ) + 2) ^ d * Real.logb 2 ((k : ℝ) + 2) ^ (2 * d - 2) := by
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have h2 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) ^ (2 * d - 2) := one_le_pow₀ (logb_ge_one k)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC h1) h2
theorem bound1_nonneg (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ C * ((k : ℝ) + 2) * Real.logb 2 ((k : ℝ) + 2) ^ 3 := by
  have := logb_ge_one k
  have : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  positivity
theorem scale1 (x C0 a b : ℝ) (hab : 0 ≤ a * b) (h : x ≤ C0 * a * b) :
    2 * x ≤ (2 * C0 + 1) * a * b := by
  nlinarith
theorem scale2 (x C0 a b : ℝ) (hC0 : 0 ≤ C0) (hab : 0 ≤ a * b) (h : x ≤ C0 * a * b) :
    x ≤ (2 * C0 + 1) * a * b := by
  nlinarith
theorem F_output (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (I : HSInstance) (c : List ℕ), IsDHS d I → IsInstCode I c →
      ∀ X, c.length ≤ X → ∀ coins : List Bool,
        ∃ I' : HSInstance, decodeInst (F d coins (Lraw c X)) = some I' ∧ IsDHS d I' ∧
          (I'.n : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
          (I'.S.card : ℝ) ≤ C * ((I.k : ℝ) + 2) ^ d * Real.logb 2 ((I.k : ℝ) + 2) ^ (2 * d - 2) ∧
          (I'.k : ℝ) ≤ C * ((I.k : ℝ) + 2) * Real.logb 2 ((I.k : ℝ) + 2) ^ 3 ∧
          (¬ IsYes I → ¬ IsYes I') := by
  obtain ⟨C0, hC0, hphi⟩ := phi_size d hd
  refine ⟨2 * C0 + 1, by linarith, ?_⟩
  intro I c hI hc X hX coins
  obtain ⟨hk, hgood, hyes, -⟩ := parse_spec d I c hI hc X hX
  rw [F_eq_Fc, hk, hyes, map_take_eq hgood]
  generalize parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2) = S0 at hgood ⊢
  generalize I.k = k
  obtain ⟨hK, hKy, hKl, -⟩ := kernel_spec d k S0 hgood
  obtain ⟨hR1, hR2, hR3, hR4, hR5, -, -⟩ := relabel_spec d _ hK
  have hlog := logb_ge_one k
  have hkpos : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hb1 := bound1_nonneg k (2 * C0 + 1) (by linarith)
  have hb2 := one_le_bound2 d k (2 * C0 + 1) (by linarith)
  have hab1 : (0:ℝ) ≤ ((k : ℝ) + 2) * Real.logb 2 ((k : ℝ) + 2) ^ 3 := by positivity
  have hab2 : (0:ℝ) ≤ ((k : ℝ) + 2) ^ d * Real.logb 2 ((k : ℝ) + 2) ^ (2 * d - 2) := by positivity
  have hno : ∃ I' : HSInstance, decodeInst noCode = some I' ∧ IsDHS d I' ∧
      (I'.n : ℝ) ≤ (2 * C0 + 1) * ((k : ℝ) + 2) * Real.logb 2 ((k : ℝ) + 2) ^ 3 ∧
      (I'.S.card : ℝ) ≤ (2 * C0 + 1) * ((k : ℝ) + 2) ^ d * Real.logb 2 ((k : ℝ) + 2) ^ (2 * d - 2) ∧
      (I'.k : ℝ) ≤ (2 * C0 + 1) * ((k : ℝ) + 2) * Real.logb 2 ((k : ℝ) + 2) ^ 3 ∧
      (¬ yesL S0 k → ¬ IsYes I') := by
    refine ⟨noInst, decode_noCode, noInst_dhs d, ?_, ?_, ?_, fun _ => noInst_not_yes⟩
    · show ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]; exact hb1
    · exact le_trans (by exact_mod_cast noInst_card) hb2
    · show ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]; exact hb1
  by_cases h1 : (relabel (kernel d k S0)).2 ≤ k
  · by_cases h2 : [] ∈ (relabel (kernel d k S0)).1
    · rw [Fc_c1 h1 h2]; exact hno
    · rw [Fc_c2 h1 h2]
      refine ⟨yesInst, decode_yesCode, yesInst_dhs d, ?_, ?_, ?_, fun hn _ => hn ?_⟩
      · show ((0:ℕ):ℝ) ≤ _
        rw [Nat.cast_zero]; exact hb1
      · exact le_trans (by exact_mod_cast yesInst_card) hb2
      · show ((0:ℕ):ℝ) ≤ _
        rw [Nat.cast_zero]; exact hb1
      · rw [hKy, hR4 k]
        refine ⟨Finset.range (relabel (kernel d k S0)).2, by simpa using h1, fun A hA => ?_⟩
        cases A with
        | nil => exact absurd hA h2
        | cons x xs => exact ⟨x, by simp, Finset.mem_range.2 (hR2 _ hA x (by simp))⟩
  · have hlen : ∀ A ∈ (relabel (kernel d k S0)).1, A.length ≤ d := fun A hA => (hR1.1 A hA).2
    obtain ⟨hG1, hG2, -, hG4⟩ := gpack_spec d _ hR1
    by_cases h3 : k < (gpack (relabel (kernel d k S0)).1).2
    · rw [Fc_c3 h1 h3]; exact hno
    · rw [Fc_c4 h1 h3]
      have hS1len : (relabel (kernel d k S0)).1.length ≤ (d * k + 1) ^ d := by rw [hR5]; exact hKl
      have hn1 : (relabel (kernel d k S0)).2 ≤ d * (d * k + 1) ^ d :=
        le_trans hR3 (le_trans (occ_le d _ (fun A hA => (hK.1 A hA).2)) (Nat.mul_le_mul_left _ hKl))
      have hXl : (gpack (relabel (kernel d k S0)).1).1.length ≤ d * k :=
        le_trans hG2 (Nat.mul_le_mul_left _ (not_lt.1 h3))
      obtain ⟨hvar, hw, hN, hNΦ⟩ := hphi k _ _ _ coins hlen hS1len hn1 hXl hG1
      obtain ⟨I', hdec, hdhs, hn, hk', hcard, hiff⟩ := out_decode d (by omega) _ _ hvar hw
      refine ⟨I', hdec, hdhs, ?_, ?_, ?_, ?_⟩
      · rw [hn]; push_cast
        exact scale1 _ _ _ _ hab1 hN
      · exact scale2 _ _ _ _ hC0.le hab2 (le_trans (by exact_mod_cast hcard) hNΦ)
      · rw [hk']
        exact scale2 _ _ _ _ hC0.le hab1 hN
      · intro hn' hy'
        apply hn'
        rw [hKy, hR4 k]
        exact phi_sound d _ k _ coins hR1 hR2 (hiff.1 hy')
open Classical in
theorem Fc_prob (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (S0 : List (List ℕ)) (hgood : goodL d S0)
    (hy : yesL S0 k) (R : ℕ) (hR : (S0.map List.length).sum * wd k ≤ R) :
    3 * 2 ^ R ≤ 4 * (Finset.univ.filter fun w : Fin R → Bool =>
      ∃ I' : HSInstance, decodeInst (Fc d (List.ofFn w) k S0) = some I' ∧ IsYes I').card := by
  obtain ⟨C0, -, hphi⟩ := phi_size d hd
  obtain ⟨hK, hKy, hKl, hKo⟩ := kernel_spec d k S0 hgood
  obtain ⟨hR1, hR2, hR3, hR4, hR5, -, -⟩ := relabel_spec d _ hK
  have hy1 : yesL (relabel (kernel d k S0)).1 k := (hR4 k).1 (hKy.1 hy)
  by_cases h1 : (relabel (kernel d k S0)).2 ≤ k
  · have h2 : [] ∉ (relabel (kernel d k S0)).1 := by
      intro h
      obtain ⟨Z, -, hZ⟩ := hy1
      obtain ⟨x, hx, -⟩ := hZ [] h
      simp at hx
    rw [Finset.filter_true_of_mem (fun w _ =>
      ⟨yesInst, by rw [Fc_c2 h1 h2]; exact decode_yesCode, yesInst_yes⟩)]
    simp
  · have hlen : ∀ A ∈ (relabel (kernel d k S0)).1, A.length ≤ d := fun A hA => (hR1.1 A hA).2
    obtain ⟨hG1, hG2, -, hG4⟩ := gpack_spec d _ hR1
    have h3 : ¬ k < (gpack (relabel (kernel d k S0)).1).2 := fun h => hG4 k h hy1
    have hS1len : (relabel (kernel d k S0)).1.length ≤ (d * k + 1) ^ d := by rw [hR5]; exact hKl
    have hn1 : (relabel (kernel d k S0)).2 ≤ d * (d * k + 1) ^ d :=
      le_trans hR3 (le_trans (occ_le d _ (fun A hA => (hK.1 A hA).2)) (Nat.mul_le_mul_left _ hKl))
    have hXl : (gpack (relabel (kernel d k S0)).1).1.length ≤ d * k :=
      le_trans hG2 (Nat.mul_le_mul_left _ (not_lt.1 h3))
    obtain ⟨Z, hZk, hZ⟩ := hy1
    set n1 := (relabel (kernel d k S0)).2 with hn1def
    set S1 := (relabel (kernel d k S0)).1 with hS1def
    set Z' := Z.filter (fun x => x < n1) with hZ'def
    have hZ'k : Z'.card ≤ k := le_trans (Finset.card_filter_le _ _) hZk
    have hZ'n : ∀ x ∈ Z', x < n1 := fun x hx => (Finset.mem_filter.1 hx).2
    have hZ' : ∀ A ∈ S1, ∃ x ∈ A, x ∈ Z' := fun A hA =>
      let ⟨x, hx, hxZ⟩ := hZ A hA
      ⟨x, hx, Finset.mem_filter.2 ⟨hxZ, hR2 A hA x hx⟩⟩
    set T := Z'.filter (fun x => x ∉ (gpack S1).1) with hTdef
    have hT : T.card ≤ k := le_trans (Finset.card_filter_le _ _) hZ'k
    have hTR : ∀ v ∈ T, (v + 1) * wd k ≤ R := by
      intro v hv
      have hv1 : v < n1 := hZ'n v (Finset.mem_filter.1 hv).1
      have : v + 1 ≤ (S0.map List.length).sum := by omega
      exact le_trans (Nat.mul_le_mul_right _ this) hR
    refine le_trans (hash_count k T hT R hTR) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hsat := phi_complete d n1 k S1 (List.ofFn w) hR1 hR2 Z' hZ'k hZ'n hZ' hw
    obtain ⟨hvar, hwd, -, -⟩ := hphi k n1 S1 _ (List.ofFn w) hlen hS1len hn1 hXl hG1
    obtain ⟨I', hdec, -, -, -, -, hiff⟩ := out_decode d (by omega) _ _ hvar hwd
    refine ⟨I', ?_, hiff.2 hsat⟩
    rw [Fc_c4 h1 h3]
    exact hdec
open Classical in
theorem F_prob (d : ℕ) (hd : 3 ≤ d) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I)
    (hc : IsInstCode I c) (hyes : IsYes I) (X : ℕ) (hX : c.length ≤ X) (R : ℕ)
    (hR : X * (2 * Nat.size (I.k + 2) + 4) ^ 2 ≤ R) :
    3 * 2 ^ R ≤ 4 * (Finset.univ.filter fun w : Fin R → Bool =>
      ∃ I' : HSInstance, decodeInst (F d (List.ofFn w) (Lraw c X)) = some I' ∧ IsYes I').card := by
  obtain ⟨hk, hgood, hyesL, hocc⟩ := parse_spec d I c hI hc X hX
  have hy : yesL (parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)) ((Lraw c X).getD 1 0) := by
    rw [hk]; exact hyesL.1 hyes
  have hR' : ((parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)).map List.length).sum *
      wd ((Lraw c X).getD 1 0) ≤ R := by
    rw [hk]
    exact le_trans (Nat.mul_le_mul hocc (wd_le _)) hR
  have key : ∀ w : List Bool, F d w (Lraw c X) = Fc d w ((Lraw c X).getD 1 0)
      (parseBlocks ((Lraw c X).getD 0 0) ((Lraw c X).drop 2)) := fun w => by
    rw [F_eq_Fc, map_take_eq hgood]
  simp only [key]
  exact Fc_prob d hd _ _ hgood hy R hR'
end HSK

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK
open ComputableTidilyInPolyTime PTB
theorem phiR_polytime (d : ℕ) : ComputableTidilyInPolyTime (phiR d) encPhiIn encPhiOut := by
  have heq : phiR d = fun q : Inp => ((yR q).N,
      (yR q).chainCls ++ (yR q).cntCls ++ (yR q).checkCls ++
        q.2.2.1.flatMap fun A => hitCls (yR q) q.1 q.2.2.2.2 (A.take d)) := by
    funext q
    rw [phiR_eq]
    simp only [phi, List.flatMap_map]
  rw [heq]
  have h := layPT_yR
  refine h.N.prod (appF (appF (appF h.chainCls h.cntCls) h.checkCls) ?_)
  refine flatMapWithInput hq3 ?_
  exact (h.comp (fst _ _)).hitCls (hq1.comp (fst _ _)) (hq5.comp (fst _ _)) (snd _ _) d
end HSK

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK
lemma PTD_cands_len (d : ℕ) (S : List (List ℕ)) (C : List ℕ) (h : C ∈ cands d S) :
    C.length < d := by
  unfold cands at h
  rw [List.mem_flatMap] at h
  obtain ⟨A, -, hA⟩ := h
  split_ifs at hA with hl
  · rw [List.mem_filter] at hA
    simpa using hA.2
  · simp at hA
lemma PTD_kstep_len (d k : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.length ≤ d) :
    ∀ A ∈ kstep d k S, A.length ≤ d := by
  intro A hA
  unfold kstep at hA
  cases h : (cands d S).find? (fun C => decide (k + 1 ≤ packCount C S)) with
  | none => rw [h] at hA; exact hS A hA
  | some C =>
    rw [h] at hA
    rw [List.mem_append, List.mem_filter, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact hS A hA.1
    · exact (PTD_cands_len d S A (List.mem_of_find?_eq_some h)).le
lemma PTD_kernel_len (d k : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.length ≤ d) :
    ∀ A ∈ kernel d k S, A.length ≤ d := by
  unfold kernel
  generalize pot S = n
  induction n generalizing S with
  | zero => simpa using hS
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (PTD_kstep_len d k S hS)
lemma PTD_relabel_len (d : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.length ≤ d) :
    ∀ A ∈ (relabel S).1, A.length ≤ d := by
  intro A hA
  simp only [relabel, List.mem_map] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  simpa using hS B hB
lemma PTD_relabel_n (S : List (List ℕ)) :
    (relabel S).2 ≤ ((relabel S).1.map List.length).sum := by
  simp only [relabel, List.map_map]
  have h1 : S.flatten.dedup.length ≤ S.flatten.length := (List.dedup_sublist _).length_le
  rw [List.length_flatten] at h1
  simpa [Function.comp_def] using h1
lemma PTD_map_take (d : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.length ≤ d) :
    S.map (List.take d) = S := by
  conv_rhs => rw [← List.map_id S]
  exact List.map_congr_left fun A hA => List.take_of_length_le (hS A hA)
def PTD_tail (d k : ℕ) (coins : List Bool) (S : List (List ℕ)) : List ℕ :=
  let S1n := relabel S
  let S1 := S1n.1
  let n1 := S1n.2
  if n1 ≤ k then (if [] ∈ S1 then noCode else yesCode) else
  let Xp := gpack S1
  if k < Xp.2 then noCode else
  let y : Lay := ⟨Xp.1.length, Nat.size n1, k⟩
  instCode (2 * y.N) y.N (pairSets y.N (phi y coins Xp.1 S1))
lemma PTD_tail_eq (d k : ℕ) (coins : List Bool) (S : List (List ℕ))
    (hS : ∀ A ∈ S, A.length ≤ d) :
    PTD_tail d k coins S =
      branchR d coins (k, (relabel S).1, (relabel S).2, gpack (relabel S).1) := by
  have h3 := PTD_map_take d _ (PTD_relabel_len d S hS)
  have h2 := PTD_relabel_n S
  simp only [PTD_tail, branchR]
  by_cases ha : (relabel S).2 ≤ k
  · simp only [ha, if_true]
  · by_cases hb : k < (gpack (relabel S).1).2
    · simp only [ha, hb, if_true, if_false]
    · have hk : min k (relabel S).2 = k := Nat.min_eq_left (le_of_lt (not_le.mp ha))
      simp only [ha, hb, if_false]
      unfold outR phiR
      simp only [h3, Nat.min_eq_left h2, hk]
theorem F_eq_branch (d : ℕ) (coins : List Bool) (L : List ℕ) :
    F d coins L = branchR d coins (preF d L) := by
  have hS0 : ∀ A ∈ (parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d), A.length ≤ d := by
    intro A hA
    simp only [List.mem_map] at hA
    obtain ⟨B, -, rfl⟩ := hA
    simp
  have := PTD_tail_eq d (L.getD 1 0) coins _ (PTD_kernel_len d (L.getD 1 0) _ hS0)
  exact this
def PTD_branchB (d : ℕ) (p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ))) : List ℕ :=
  if decide (p.2.2.2.1 ≤ p.2.1) then (if decide ([] ∈ p.2.2.1) then noCode else yesCode)
  else if decide (p.2.1 < p.2.2.2.2.2) then noCode
  else outR (phiR d (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1))
lemma PTD_branchB_eq (d : ℕ) (p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ))) :
    PTD_branchB d p = branchR d p.1 p.2 := by
  simp only [PTD_branchB, branchR, decide_eq_true_eq]
section
open ComputableTidilyInPolyTime
abbrev PTD_R3 : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat
abbrev PTD_R2 : ℕ × (List ℕ × ℕ) ↪ List Bool := encPair encNat PTD_R3
abbrev PTD_R1 : List (List ℕ) × ℕ × (List ℕ × ℕ) ↪ List Bool :=
  encPair (encList (encList encNat)) PTD_R2
lemma PTD_branch_polytime (d : ℕ) :
    ComputableTidilyInPolyTime (PTD_branchB d) (encPair encBits encPre) encOut := by
  have h0 : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2)
      (encPair encBits encPre) (encPair encNat PTD_R1) := snd encBits encPre
  have h1 : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2)
      (encPair encBits encPre) PTD_R1 := (snd encNat PTD_R1).comp h0
  have h2 : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.2)
      (encPair encBits encPre) PTD_R2 := (snd (encList (encList encNat)) PTD_R2).comp h1
  have h3 : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.2.2)
      (encPair encBits encPre) PTD_R3 := (snd encNat PTD_R3).comp h2
  have pc : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.1)
      (encPair encBits encPre) encBits := fst encBits encPre
  have pk : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.1)
      (encPair encBits encPre) encNat := (fst encNat PTD_R1).comp h0
  have pS : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.1)
      (encPair encBits encPre) (encList (encList encNat)) :=
    (fst (encList (encList encNat)) PTD_R2).comp h1
  have pn : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.2.1)
      (encPair encBits encPre) encNat := (fst encNat PTD_R3).comp h2
  have pX : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.2.2.1)
      (encPair encBits encPre) (encList encNat) := (fst (encList encNat) encNat).comp h3
  have pc2 : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) => p.2.2.2.2.2)
      (encPair encBits encPre) encNat := (snd (encList encNat) encNat).comp h3
  have harg : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1))
      (encPair encBits encPre) encPhiIn :=
    pc.prod (pk.prod (pS.prod (pn.prod pX)))
  have hlast : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) =>
        outR (phiR d (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)))
      (encPair encBits encPre) encOut :=
    outR_polytime.comp ((phiR_polytime d).comp harg)
  have hle : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) =>
        decide (p.2.2.2.1 ≤ p.2.1)) (encPair encBits encPre) encBool := binary_le' pn pk
  have hlt : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) =>
        decide (p.2.1 < p.2.2.2.2.2)) (encPair encBits encPre) encBool := binary_lt' pk pc2
  have hmem : ComputableTidilyInPolyTime
      (fun p : List Bool × (ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) =>
        decide (([] : List ℕ) ∈ p.2.2.1)) (encPair encBits encPre) encBool :=
    decide_mem pS (const [])
  exact ite' hle (ite' hmem (const _) (const _)) (ite' hlt (const _) hlast)
theorem F_polytime (d : ℕ) :
    ComputableTidilyInPolyTime (fun a : List Bool × List ℕ => F d a.1 a.2) encIn encOut := by
  have hfun : (fun a : List Bool × List ℕ => F d a.1 a.2) =
      fun a => PTD_branchB d (a.1, preF d a.2) := by
    funext a
    rw [PTD_branchB_eq, F_eq_branch]
  rw [hfun]
  have hpre : ComputableTidilyInPolyTime (fun a : List Bool × List ℕ => (a.1, preF d a.2))
      encIn (encPair encBits encPre) :=
    (fst encBits (encList encNat)).prod ((pre_polytime d).comp (snd encBits (encList encNat)))
  exact (PTD_branch_polytime d).comp hpre
end
end HSK

end


