-- Prove2me | Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
-- name    : ForgetAltPkA_L01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:27.944911+00:00
-- url     : https://prove2.me/theorems/3d43597b-ee2f-5a00-b7a4-9205a474a387
-- title:
--   Forgetting Alternation packaged proof, part 01_000
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L01_000` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_6d.hex_db.Def_Submission_ThreeSumApsp_Lang_Compiler_Simulation
import Definitions.hex_b6.hex_5b.Def_Submission_ThreeSumApsp_Lang_Compiler_StartUp
import Definitions.hex_4d.hex_02.Def_Submission_ThreeSumApsp_Lang_Compiler_WholeProgram
import Theorems.hex_e6.hex_ea.Thm_Light_Compiler_Fits_inRange
import Theorems.hex_04.hex_63.Thm_Light_Compiler_Rel_read
import Theorems.hex_de.hex_ec.Thm_Light_Compiler_Sizes_inRange_neg_one
import Theorems.hex_80.hex_2f.Thm_Light_Compiler_agreeOutside_startMem
import Theorems.hex_ac.hex_7f.Thm_Light_Compiler_codeAt_mainStmt
import Theorems.hex_a2.hex_85.Thm_Light_Compiler_codeAt_tailCode
import Theorems.hex_90.hex_a8.Thm_Light_Compiler_rel_startMem
import Theorems.hex_f0.hex_31.Thm_Light_Compiler_sim
import Theorems.hex_49.hex_06.Thm_Light_Compiler_size_mainStmt
import Theorems.hex_45.hex_72.Thm_Light_Compiler_steps_start
import Theorems.hex_6c.hex_6a.Thm_Light_Compiler_three_le_frameSize
import Theorems.hex_32.hex_80.Thm_Light_Compiler_two_mul_frameSize_add_le_dispPos
import Theorems.hex_f0.hex_87.Thm_Light_Compiler_width_mainStmt
import Definitions.hex_db.hex_d1.Def_WeightedCache3SUM_Alias_e0bdc711e9667f3c
import Theorems.hex_fe.hex_87.Thm_Light_bounded_frame
import Theorems.hex_01.hex_51.Thm_ThreeSumApsp_WordRam_AgreeOutside_cell
import Theorems.hex_e8.hex_7b.Thm_ThreeSumApsp_WordRam_AgreeOutside_read
import Theorems.hex_a4.hex_39.Thm_ThreeSumApsp_WordRam_AgreeOutside_refl
import Theorems.hex_ca.hex_48.Thm_ThreeSumApsp_WordRam_AgreeOutside_trans
import Theorems.hex_68.hex_0c.Thm_ThreeSumApsp_WordRam_AgreeOutside_trans_union
import Theorems.hex_8f.hex_af.Thm_ThreeSumApsp_WordRam_AgreeOutside_update
import Theorems.hex_6a.hex_1b.Thm_ThreeSumApsp_WordRam_CodeAt_cast_pos
import Theorems.hex_23.hex_8d.Thm_ThreeSumApsp_WordRam_CodeAt_head
import Theorems.hex_60.hex_61.Thm_ThreeSumApsp_WordRam_CodeAt_tail
import Theorems.hex_71.hex_b8.Thm_ThreeSumApsp_WordRam_Steps_cast_pos
import Theorems.hex_79.hex_46.Thm_ThreeSumApsp_WordRam_Steps_refl
import Theorems.hex_00.hex_d9.Thm_ThreeSumApsp_WordRam_Steps_trans
import Theorems.hex_f8.hex_06.Thm_ThreeSumApsp_WordRam_effects_cons
import Theorems.hex_41.hex_fd.Thm_ThreeSumApsp_WordRam_effects_nil
import Theorems.hex_d5.hex_34.Thm_ThreeSumApsp_WordRam_exec_mono
import Theorems.hex_d8.hex_fa.Thm_ThreeSumApsp_WordRam_exec_of_steps
import Theorems.hex_26.hex_49.Thm_ThreeSumApsp_WordRam_step_accept
import Theorems.hex_b4.hex_9b.Thm_ThreeSumApsp_WordRam_step_reject
import Theorems.hex_f1.hex_05.Thm_ThreeSumApsp_WordRam_steps_add
import Theorems.hex_64.hex_89.Thm_ThreeSumApsp_WordRam_steps_bltz
import Theorems.hex_e1.hex_50.Thm_ThreeSumApsp_WordRam_steps_sub
import Theorems.hex_ce.hex_ce.Thm_ThreeSumApsp_WordRam_toInt_wd
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Definitions.hex_51.hex_36.Def_EvenCycleListing723_RAM_LightLib
import Mathlib
import Definitions.hex_0a.hex_63.Def_ForgetAlt_Layouts
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
import Definitions.hex_ae.hex_87.Def_Submission_ThreeSumApsp_Machine_Steps
import Definitions.hex_a8.hex_50.Def_Submission_ThreeSumApsp_Lang_Compiler_ProgramCode
import Theorems.hex_d1.hex_08.Thm_ThreeSumApsp_WordRam_exec_succ_of_step
set_option autoImplicit false
section
set_option linter.unusedSimpArgs false
attribute [local simp] ThreeSumApsp.WordRam.effects_cons
attribute [local simp] ThreeSumApsp.WordRam.effects_nil
section
open ThreeSumApsp.WordRam
namespace ForgetAlt.FA.Comp
open Light Light.Compiler
open EndStatement (Instr exec)
variable {W : ℕ}
theorem steps_tail {code : List Instr} {pos : ℕ} {dec : Bool} (hcode : CodeAt code pos (tailCode dec pos))
    {m : ℤ → BitVec W} {r : ℤ} (hres : m (cStack mainFrame) = wd W r) (hzero : m cZERO = wd W 0) (hr : InRange W (-r)) :
    ∃ (n : ℕ) (cfg : Cfg W), n ≤ 3 ∧ Steps code n ⟨pos, m⟩ cfg ∧ Verdict code dec r m cfg := by
  have copy : Steps code 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m cRESULT (wd W r)⟩ :=
    add_zero r ▸ steps_add hcode hres hzero
  cases dec with
  | false =>
    have read : Function.update m cRESULT (wd W r) cRESULT = wd W r := Function.update_self ..
    exact ⟨1, _, by omega, copy, step_accept hcode.tail.head, read, (AgreeOutside.refl _ m).update (by simp) _⟩
  |
    true =>
    have rest : CodeAt code (pos + 1) [.sub cD cZERO (cStack mainFrame), .bltz cD (pos + 4), .reject, .accept] :=
      hcode.tail
    have run :=
      (copy.trans
            (steps_sub rest
              (by
                ((repeat
                      (first
                        | rw [_root_.Function.update_self]
                        |
                          rw [_root_.Function.update_of_ne
                              (by
                                (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff,
                                        _root_.Light.Compiler.Constants, _root_.Light.Compiler.Scratch,
                                        _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                                        _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                                        _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff,
                                        _root_.Light.Compiler.mem_stack_iff, _root_.Light.Compiler.mem_pool_iff,
                                        _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                                        _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                                        _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG,
                                        _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                                        _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                                        _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                                        _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                                        _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                                        _root_.false_or, _root_.or_false] <;> intros <;> omega))]));
                  exact hzero))
              (by
                ((repeat
                      (first
                        | rw [_root_.Function.update_self]
                        |
                          rw [_root_.Function.update_of_ne
                              (by
                                (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff,
                                        _root_.Light.Compiler.Constants, _root_.Light.Compiler.Scratch,
                                        _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                                        _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                                        _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff,
                                        _root_.Light.Compiler.mem_stack_iff, _root_.Light.Compiler.mem_pool_iff,
                                        _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                                        _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                                        _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG,
                                        _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                                        _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                                        _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                                        _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                                        _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                                        _root_.false_or, _root_.or_false] <;> intros <;> omega))]));
                  exact hres)))).trans
        (steps_bltz rest.tail (Function.update_self ..) (by rwa [zero_sub]))
    have keep :
      AgreeOutside { cRESULT, cD } m (Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r))) :=
      ((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _
    have read : Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r)) cRESULT = wd W r := by
      (repeat
          (first
            | rw [_root_.Function.update_self]
            |
              rw [_root_.Function.update_of_ne
                  (by
                    (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                            _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable,
                            _root_.Light.Compiler.MainFrame, _root_.Set.mem_union, _root_.Set.mem_insert_iff,
                            _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff,
                            _root_.Light.Compiler.mem_stack_iff, _root_.Light.Compiler.mem_pool_iff,
                            _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2, _root_.Light.Compiler.cRESULT,
                            _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG,
                            _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR, _root_.Light.Compiler.cRET,
                            _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD,
                            _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                            _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                            _root_.false_or, _root_.or_false] <;> intros <;> omega))]))
    by_cases hpos : 0 < r
    · rw [if_pos (by omega)] at run
      exact ⟨3, _, le_rfl, run, (step_accept rest.tail.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩
    · rw [if_neg (by omega)] at run
      exact ⟨3, _, le_rfl, run, (step_reject rest.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩
theorem frame_le_stackCells (P : Program) (lim : Limits) : mainFrame + frameSize P + 1 ≤ stackCells P lim :=
  by
  have := Nat.le_mul_of_pos_right (frameSize P + 1) (show 0 < lim.depth + 1 by omega)
  unfold stackCells
  omega
section setting
open Light.Compiler
variable {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool}
variable (hfit : Fits W lim (dispPos P dec) (stackCells P lim))
theorem start_mainStmt {σ : State} {m : ℤ → BitVec W} (hσ : σ.Bounded lim)
    (R : Rel (setting P p0 dec hfit).toSizes σ mainFrame m) :
    Start (setting P p0 dec hfit) 0 (mainStmt p0) σ mainPos mainFrame m
    where
  rel := R
  low := by decide
  high := (Nat.le_succ _).trans (frame_le_stackCells P lim)
  codeAt := codeAt_mainStmt P p0 dec
  below := by
    have := two_mul_frameSize_add_le_dispPos P dec
    simp only [size_mainStmt, setting, codeLayout, mainPos]
    omega
  width := (width_mainStmt p0).trans_le (three_le_frameSize P)
  bounded := hσ
  room := by
    simp only [setting, codeLayout, stackCells, Nat.sub_zero, Nat.mul_succ]
    omega
theorem not_mem_of_far {a : ℤ} (ha : a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a) :
    a ∉
      Constants (dispPos P dec) ∪ ({ cFP } ∪ MainFrame (frameSize P)) ∪
          Writable (setting P p0 dec hfit).toSizes mainFrame ∪
        { cRESULT, cD } :=
  by
  have hframe := frame_le_stackCells P lim
  have htemps := two_mul_frameSize_add_le_dispPos P dec
  have hstack : 2 * stackCells P lim ≤ lowCell P dec lim := le_max_left _ _
  have hpool : 25 + 4 * dispPos P dec ≤ lowCell P dec lim := le_max_right _ _
  simp only [Writable, setting, codeLayout]
  rcases ha with ha | ha <;> (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
            _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
            _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
            _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
            _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
            _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO,
            _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
            _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD,
            _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
            _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true, _root_.false_or,
            _root_.or_false] <;> intros <;> omega)
end setting
theorem run_to_tail {lim : Limits} {P : Program} {p0 : ℕ} {μ : ℕ → ℤ} {i j : ℤ} {σ' : State} {c : ℕ}
    {m : ℤ → BitVec W} (h : Exec lim P 0 (mainStmt p0) ⟨frame [0, i, j], μ⟩ σ' c)
    (hfit : Fits W lim (dispPos P false) (stackCells P lim))
    (hrep : ∀ a < lim.space, m (a : ℤ) = wd W (μ a)) (hbd : ∀ a, |μ a| ≤ lim.word)
    (harg1 : m cARG1 = wd W i) (harg2 : m cARG2 = wd W j) (hi : |i| ≤ lim.word) (hj : |j| ≤ lim.word) :
    ∃ (n : ℕ) (m' : ℤ → BitVec W), n ≤ ramSteps P false c ∧
      Steps (compileProgram P p0 false) n ⟨0, m⟩ ⟨tailPos (frameSize P) + 1, m'⟩ ∧
      (∀ a < lim.space, m' (a : ℤ) = wd W (σ'.mem a)) ∧ σ'.Bounded lim ∧
      (m' cRESULT).toInt = σ'.loc 0 ∧ m' cARG1 = m cARG1 ∧ m' cARG2 = m cARG2 ∧
      (∀ a : ℤ, a < -(lowCell P false lim : ℤ) ∨ (lim.space : ℤ) ≤ a → m' a = m a) ∧
      m' cNEG = wd W (-1) ∧ m' cZERO = wd W 0 := by
  have hF := three_le_frameSize P
  have hdisp := two_mul_frameSize_add_le_dispPos P false
  have hσ : State.Bounded lim ⟨frame [0, i, j], μ⟩ :=
    bounded_frame (by simp [hi, hj, (abs_nonneg i).trans hi]) hbd
  have hσ' := h.bounded hσ
  have run₁ := steps_start P p0 false (setting P p0 false hfit).inRange_neg_one m
  have keep₁ := agreeOutside_startMem hF (dispPos P false) m
  obtain ⟨m', n, fin⟩ :=
    sim (setting P p0 false hfit) h mainPos mainFrame _
      (start_mainStmt hfit hσ
        (rel_startMem _ hF (by simp only [setting, codeLayout, mainFrame]; omega) hrep harg1 harg2))
  have hn : n ≤ stepsPerStep (dispPos P false) * c := fin.le
  have run₂ :=
    fin.run.cast_pos (p' := tailPos (frameSize P))
      (by simp only [tailPos, size_mainStmt, setting, codeLayout])
  have hcode := codeAt_tailCode P p0 false
  have hres := fin.rel.loc 0 (show 0 < frameSize P by omega)
  have copy : Steps (compileProgram P p0 false) 1 ⟨tailPos (frameSize P), m'⟩
      ⟨tailPos (frameSize P) + 1, Function.update m' cRESULT (wd W (σ'.loc 0))⟩ :=
    add_zero (σ'.loc 0) ▸ steps_add hcode hres fin.rel.zero
  have run := (run₁.trans run₂).trans copy
  have kt : AgreeOutside {cRESULT, cD} m' (Function.update m' cRESULT (wd W (σ'.loc 0))) :=
    (AgreeOutside.refl _ m').update (by simp) _
  have keep := (keep₁.trans_union fin.agree).trans_union kt
  have far (a : ℤ) ha : Function.update m' cRESULT (wd W (σ'.loc 0)) a = m a :=
    keep.cell (not_mem_of_far hfit ha)
  refine ⟨_, _, ?_, run, ?_, hσ', ?_, ?_, ?_, far, ?_, ?_⟩
  · simp only [ramSteps, startCost]
    omega
  · intro a ha
    rw [Function.update_of_ne (by simp [cRESULT])]
    exact fin.rel.mem a ha
  · rw [Function.update_self]
    exact toInt_wd (hfit.inRange (hσ'.1 0))
  · exact keep.cell (by
      (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff,
                                        _root_.Light.Compiler.Constants, _root_.Light.Compiler.Scratch,
                                        _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                                        _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                                        _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff,
                                        _root_.Light.Compiler.mem_stack_iff, _root_.Light.Compiler.mem_pool_iff,
                                        _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                                        _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                                        _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG,
                                        _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                                        _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                                        _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                                        _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                                        _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                                        _root_.false_or, _root_.or_false] <;> intros <;> omega))
  · exact keep.cell (by
      (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff,
                                        _root_.Light.Compiler.Constants, _root_.Light.Compiler.Scratch,
                                        _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                                        _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                                        _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff,
                                        _root_.Light.Compiler.mem_stack_iff, _root_.Light.Compiler.mem_pool_iff,
                                        _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                                        _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                                        _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG,
                                        _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                                        _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                                        _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                                        _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                                        _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                                        _root_.false_or, _root_.or_false] <;> intros <;> omega))
  · rw [Function.update_of_ne (by simp [cRESULT, cNEG])]
    exact fin.rel.neg
  · rw [Function.update_of_ne (by simp [cRESULT, cZERO])]
    exact fin.rel.zero
theorem codeAt_accept (P : Program) (p0 : ℕ) :
    (compileProgram P p0 false).getD (tailPos (frameSize P) + 1) .reject = .accept := by
  have h := (codeAt_tailCode P p0 false).tail.head
  exact h
theorem steps_patch {code code' : List Instr}
    (hagree : ∀ pc, code'.getD pc .reject = code.getD pc .reject ∨
      code.getD pc .reject = .accept ∨ code.getD pc .reject = .reject) :
    ∀ {n : ℕ} {c c' : Cfg W}, Steps code n c c' → Steps code' n c c'
  | 0, _, _, h => h
  | n + 1, c, c', ⟨c₁, h1, h2⟩ => by
    refine ⟨c₁, ?_, steps_patch hagree h2⟩
    rcases hagree c.pc with e | e | e
    · simp only [step] at h1 ⊢
      rw [e]; exact h1
    · simp only [step] at h1; rw [e] at h1; simp at h1
    · simp only [step] at h1; rw [e] at h1; simp at h1
end ForgetAlt.FA.Comp
end
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA
open Light ECL
def PB (B : ℤ) (σ : State) : Prop := (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ B) ∧ ∀ a, 0 ≤ σ.mem a ∧ σ.mem a ≤ B
theorem PB.bnd {B : ℤ} {σ : State} (h : PB B σ) : Bnd B σ :=
  ⟨fun x => abs_le.mpr ⟨by linarith [(h.1 x).1, (h.1 x).2], (h.1 x).2⟩,
   fun a => abs_le.mpr ⟨by linarith [(h.2 a).1, (h.2 a).2], (h.2 a).2⟩⟩
def _root_.Light.Expr.faOK (e : Expr) : Bool :=
  e.eclAddrOK && decide (e.eclDg ≤ 4) && decide (e.eclCf ≤ 4096)
theorem Expr.val_nonneg_of_noSub {B : ℤ} {σ : State} (h : PB B σ) :
    ∀ e : Expr, e.eclNoSub = true → 0 ≤ e.val σ
  | .const n, _ => by simp [Expr.val]
  | .var x, _ => (h.1 x).1
  | .load a, _ => (h.2 _).1
  | .op .add a b, he => by
      simp only [Expr.eclNoSub, Bool.and_eq_true] at he
      simp only [Expr.val, Op.eval]
      have := Expr.val_nonneg_of_noSub h a he.1
      have := Expr.val_nonneg_of_noSub h b he.2
      positivity
  | .op .mul a b, he => by
      simp only [Expr.eclNoSub, Bool.and_eq_true] at he
      simp only [Expr.val, Op.eval]
      have := Expr.val_nonneg_of_noSub h a he.1
      have := Expr.val_nonneg_of_noSub h b he.2
      positivity
  | .op .sub _ _, he => by simp [Expr.eclNoSub] at he
structure LimOK (lim : Limits) (B : ℤ) : Prop where
  one_le : 1 ≤ B
  space : (4096 : ℤ) * B ^ 3 < lim.space
  word : (4096 : ℤ) * B ^ 4 ≤ lim.word
theorem Expr.loadsOK_of {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B) :
    ∀ e : Expr, e.eclAddrOK = true → e.eclCLe B → e.eclLOK lim σ
  | .const _, _, _ => trivial
  | .var _, _, _ => trivial
  | .load a, he, hc => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      refine ⟨Expr.loadsOK_of h hl a h1 hc, Expr.val_nonneg_of_noSub h a h2, ?_⟩
      have hv := a.eclAbs h.bnd hl.one_le hc
      have hB := hl.one_le
      have e1 : B ^ a.eclDg ≤ B ^ 3 := pow_mono_B hB h3
      have e2 : (a.eclCf : ℤ) ≤ 4096 := by exact_mod_cast h4
      have e3 : (0 : ℤ) ≤ B ^ a.eclDg := by positivity
      have : (a.eclCf : ℤ) * B ^ a.eclDg ≤ 4096 * B ^ 3 := by
        calc (a.eclCf : ℤ) * B ^ a.eclDg ≤ 4096 * B ^ a.eclDg := by gcongr
          _ ≤ 4096 * B ^ 3 := by gcongr
      have := hl.space
      have := (abs_le.mp hv).2
      omega
  | .op _ a b, he, hc => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true] at he
      exact ⟨Expr.loadsOK_of h hl a he.1 hc.1, Expr.loadsOK_of h hl b he.2 hc.2⟩
theorem Expr.safe {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B)
    (e : Expr) (he : e.faOK = true) (hc : e.eclCLe B) : e.Safe lim σ := by
  simp only [Expr.faOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  refine e.eclSafe h.bnd hl.one_le hl.word hc (Expr.loadsOK_of h hl e h1 hc) h1 ?_
  have hB := hl.one_le
  have e1 : B ^ e.eclDg ≤ B ^ 4 := pow_mono_B hB h2
  have e2 : (e.eclCf : ℤ) ≤ 4096 := by exact_mod_cast h3
  have e3 : (0 : ℤ) ≤ B ^ e.eclDg := by positivity
  calc (e.eclCf : ℤ) * B ^ e.eclDg ≤ 4096 * B ^ e.eclDg := by gcongr
    _ ≤ 4096 * B ^ 4 := by gcongr
    _ ≤ lim.word := hl.word
theorem Cond.safe {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B)
    (c : Cond) (he : (match c with | .lt a b => a.faOK && b.faOK | .eq a b => a.faOK && b.faOK) = true)
    (hc : match c with | .lt a b => a.eclCLe B ∧ b.eclCLe B | .eq a b => a.eclCLe B ∧ b.eclCLe B) :
    c.Safe lim σ := by
  cases c with
  | lt a b =>
    simp only [Bool.and_eq_true] at he
    exact ⟨Expr.safe h hl a he.1 hc.1, Expr.safe h hl b he.2 hc.2⟩
  | eq a b =>
    simp only [Bool.and_eq_true] at he
    exact ⟨Expr.safe h hl a he.1 hc.1, Expr.safe h hl b he.2 hc.2⟩
structure Ctx where
  n : ℕ
  m : ℕ
  lim : Limits
  B : ℤ
  hl : LimOK lim B
  hB : 1024 * ((n : ℤ) + m + 2) ≤ B
  hdepth : 16 * (m + 2) ≤ lim.depth
def BASE (m : ℕ) : ℕ := 7 * m + 200
def cell (m r i : ℕ) : ℕ := BASE m + r + 64 * i
def ar (m : ℕ) (μ : ℕ → ℤ) (r i : ℕ) : ℤ := μ (cell m r i)
theorem cell_inj {m r r' i i' : ℕ} (hr : r < 64) (hr' : r' < 64) (h : cell m r i = cell m r' i') :
    r = r' ∧ i = i' := by
  unfold cell BASE at h; omega
theorem cell_ge {m r i : ℕ} : 7 * m + 200 ≤ cell m r i := by unfold cell BASE; omega
def MB (B : ℤ) (μ : ℕ → ℤ) : Prop := ∀ a, 0 ≤ μ a ∧ μ a ≤ B
def Std (c : Ctx) (μ : ℕ → ℤ) : Prop := MB c.B μ ∧ μ 4 = (BASE c.m : ℤ)
def Same (c : Ctx) (hs rs : List ℕ) (extra : ℕ → Prop) (μ μ' : ℕ → ℤ) : Prop :=
  ∀ a, a ∉ hs → (∀ r ∈ rs, ∀ i, a ≠ cell c.m r i) → ¬ extra a → μ' a = μ a
theorem Same.refl (c : Ctx) (hs rs : List ℕ) (extra : ℕ → Prop) (μ : ℕ → ℤ) : Same c hs rs extra μ μ :=
  fun _ _ _ _ => rfl
theorem Same.trans {c : Ctx} {hs rs : List ℕ} {extra : ℕ → Prop} {μ μ' μ'' : ℕ → ℤ}
    (h1 : Same c hs rs extra μ μ') (h2 : Same c hs rs extra μ' μ'') : Same c hs rs extra μ μ'' :=
  fun a h1' h2' h3' => (h2 a h1' h2' h3').trans (h1 a h1' h2' h3')
theorem Same.mono {c : Ctx} {hs rs hs' rs' : List ℕ} {extra extra' : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs extra μ μ') (hh : hs ⊆ hs') (hr : rs ⊆ rs') (he : ∀ a, extra a → extra' a) :
    Same c hs' rs' extra' μ μ' :=
  fun a h1 h2 h3 => h a (fun h' => h1 (hh h')) (fun r hrr i => h2 r (hr hrr) i) (fun h' => h3 (he a h'))
theorem Same.store_arr {c : Ctx} {hs rs : List ℕ} {extra : ℕ → Prop} {r i : ℕ} (hr : r ∈ rs)
    (μ : ℕ → ℤ) (v : ℤ) : Same c hs rs extra μ (Function.update μ (cell c.m r i) v) := by
  intro a _ h2 _
  rw [Function.update_of_ne (h2 r hr i)]
theorem Same.store_hdr {c : Ctx} {hs rs : List ℕ} {extra : ℕ → Prop} {a0 : ℕ} (ha : a0 ∈ hs)
    (μ : ℕ → ℤ) (v : ℤ) : Same c hs rs extra μ (Function.update μ a0 v) := by
  intro a h1 _ _
  rw [Function.update_of_ne (fun h => h1 (by rw [h]; exact ha))]
theorem Same.store_extra {c : Ctx} {hs rs : List ℕ} {extra : ℕ → Prop} {a0 : ℕ} (ha : extra a0)
    (μ : ℕ → ℤ) (v : ℤ) : Same c hs rs extra μ (Function.update μ a0 v) := by
  intro a _ _ h3
  rw [Function.update_of_ne (fun h => h3 (by rw [h]; exact ha))]
def SpecP (c : Ctx) (P : Program) (h : ℕ) (body : Stmt) (args : List ℤ) (Pre : (ℕ → ℤ) → Prop)
    (T : (ℕ → ℤ) → ℕ) (Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop) : Prop :=
  (∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) →
  ∀ d (μ : ℕ → ℤ), d + h ≤ c.lim.depth → Std c μ → Pre μ →
    Ends c.lim P d body ⟨frame (0 :: args), μ⟩ (T μ)
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ Post μ σ'.mem (σ'.loc 0))
def SpecP0 (c : Ctx) (P : Program) (h : ℕ) (body : Stmt) (args : List ℤ) (Pre : (ℕ → ℤ) → Prop)
    (T : (ℕ → ℤ) → ℕ) (Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop) : Prop :=
  (∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) →
  ∀ d (μ : ℕ → ℤ), d + h ≤ c.lim.depth → MB c.B μ → Pre μ →
    Ends c.lim P d body ⟨frame (0 :: args), μ⟩ (T μ)
      (fun σ' => MB c.B σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ Post μ σ'.mem (σ'.loc 0))
def C (x : ℕ) : Expr := .const x
def V (x : ℕ) : Expr := .var x
def addE (a b : Expr) : Expr := .op .add a b
def subE (a b : Expr) : Expr := .op .sub a b
def mulE (a b : Expr) : Expr := .op .mul a b
def ldE (a : Expr) : Expr := .load a
def hdE (h : ℕ) : Expr := .load (C h)
def A (r : ℕ) (e : Expr) : Expr := addE (addE (hdE 4) (C r)) (mulE (C 64) e)
def rdE (r : ℕ) (e : Expr) : Expr := .load (A r e)
def wr (r : ℕ) (e x : Expr) : Stmt := .store (A r e) x
def forL (x : ℕ) (lo hi : Expr) (body : Stmt) : Stmt :=
  .seq (.set x lo) (.while (.lt (V x) hi) (.seq body (.set x (addE (V x) (C 1)))))
@[simp] theorem val_C (σ : State) (x : ℕ) : (C x).val σ = x := rfl
@[simp] theorem val_V (σ : State) (x : ℕ) : (V x).val σ = σ.loc x := rfl
@[simp] theorem val_add (σ : State) (a b : Expr) : (addE a b).val σ = a.val σ + b.val σ := rfl
@[simp] theorem val_sub (σ : State) (a b : Expr) : (subE a b).val σ = a.val σ - b.val σ := rfl
@[simp] theorem val_mul (σ : State) (a b : Expr) : (mulE a b).val σ = a.val σ * b.val σ := rfl
@[simp] theorem val_hdE (σ : State) (h : ℕ) : (hdE h).val σ = σ.mem h := rfl
theorem val_A {σ : State} {m : ℕ} (h4 : σ.mem 4 = (BASE m : ℤ)) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val σ = i) : (A r e).val σ = (cell m r i : ℤ) := by
  simp only [A, val_add, val_hdE, val_C, val_mul, h4, hi, cell]; push_cast; ring
theorem val_rdE {σ : State} {m : ℕ} (h4 : σ.mem 4 = (BASE m : ℤ)) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val σ = i) : (rdE r e).val σ = ar m σ.mem r i := by
  simp only [rdE, Expr.val]; rw [val_A h4 r e i hi]; simp [ar]
theorem ar_update_same {m r i : ℕ} (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r i = v := by
  simp [ar]
theorem ar_update_ne {m r r' i j : ℕ} (hr : r < 64) (hr' : r' < 64) (μ : ℕ → ℤ) (v : ℤ)
    (h : r' ≠ r ∨ j ≠ i) : ar m (Function.update μ (cell m r i) v) r' j = ar m μ r' j := by
  simp only [ar]
  rw [Function.update_of_ne]
  intro he
  have := cell_inj hr' hr he
  omega
theorem ar_update_hdr {m r j a : ℕ} (ha : a < 7 * m + 200) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ a v) r j = ar m μ r j := by
  simp only [ar]
  rw [Function.update_of_ne]
  have := @cell_ge m r j
  omega
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem Ends.forL' {σ : State} {x : ℕ} {lo hi : Expr} {body : Stmt} {Q : State → Prop} {T : ℕ}
    (a b : ℕ) (hab : a ≤ b) (I : ℕ → State → Prop) (cb : ℕ → ℕ)
    (hlo : lo.Safe lim σ) (hloval : lo.val σ = a)
    (hinit : I a { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hcond : ∀ j σ', a ≤ j → j ≤ b → I j σ' → σ'.loc x = j ∧ hi.Safe lim σ' ∧ hi.val σ' = b)
    (hincr : ∀ j σ', a ≤ j → j < b → I j σ' → ((j : ℤ) + 1) ≤ lim.word)
    (hbody : ∀ j σ', a ≤ j → j < b → I j σ' →
      Ends lim P d body σ' (cb j) (fun σ'' => σ''.loc x = j ∧
        I (j + 1) { σ'' with loc := Function.update σ''.loc x ((j : ℤ) + 1) }))
    (hQ : ∀ σ', I b σ' → Q σ')
    (hT : lo.cost + 1 + (∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4))) + (hi.cost + 3) ≤ T) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  unfold forL
  refine Ends.seq' (lo.cost + 1)
    ((∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4))) + (hi.cost + 3))
    (Ends.set' hlo le_rfl ?_) (by omega)
  rw [hloval]
  let J : ℕ → State → Prop := fun i σ' => I (a + i) σ'
  have key := Ends.while (lim := lim) (P := P) (d := d)
    (c := .lt (V x) hi) (s := .seq body (.set x (addE (V x) (C 1)))) (Q := Q)
    J (b - a) (fun i => cb (a + i) + 4) (by simpa [J] using hinit) ?_ ?_
  · refine Ends.mono' key ?_ (fun _ h => h)
    simp only [Cond.cost, Expr.cost, V]
    have : ∑ i ∈ Finset.range (b - a), (1 + hi.cost + 1 + 1 + (cb (a + i) + 4)) =
        ∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; omega
  · intro i σ' hi' hJ
    obtain ⟨hx, hs, hv⟩ := hcond (a + i) σ' (by omega) (by omega) hJ
    refine ⟨⟨trivial, hs⟩, ?_, ?_⟩
    · show (V x).val σ' < hi.val σ'
      rw [val_V, hx, hv]; push_cast; omega
    · refine Ends.seq' (cb (a + i)) 4 ?_ (le_refl _)
      refine Ends.mono' (hbody (a + i) σ' (by omega) (by omega) hJ) le_rfl ?_
      rintro σ'' ⟨hx'', hI''⟩
      refine Ends.set' ⟨trivial, ?_, ?_⟩ (by simp [Expr.cost, addE, V, C]) ?_
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have := hincr (a + i) σ' (by omega) (by omega) hJ
        push_cast; omega
      · show |σ''.loc x + 1| ≤ lim.word
        have := hincr (a + i) σ' (by omega) (by omega) hJ
        rw [hx'', abs_of_nonneg (by positivity)]; push_cast at this ⊢; omega
      · show J (i + 1) _
        simp only [J, addE, Expr.val, Op.eval, val_V, val_C, hx'']
        rw [show a + (i + 1) = a + i + 1 by ring]
        push_cast at hI'' ⊢
        exact hI''
  · intro σ' hJ
    obtain ⟨hx, hs, hv⟩ := hcond (a + (b - a)) σ' (by omega) (by omega) hJ
    refine ⟨⟨trivial, hs⟩, ?_, hQ σ' (by simpa [J, show a + (b - a) = b by omega] using hJ)⟩
    show ¬ (V x).val σ' < hi.val σ'
    rw [val_V, hx, hv]; push_cast; omega
end
theorem Ctx.B_ge (c : Ctx) : (2048 : ℤ) ≤ c.B := by have := c.hB; omega
theorem Ctx.B_nonneg (c : Ctx) : (0 : ℤ) ≤ c.B := by have := c.B_ge; omega
theorem Ctx.B4 (c : Ctx) : 1000 * c.B ≤ c.lim.word := by
  have h1 := c.B_ge
  have hw := c.hl.word
  have : c.B ≤ c.B ^ 4 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 4 := pow_le_pow_right₀ (by omega) (by norm_num)
  nlinarith
theorem Ctx.small_word (c : Ctx) {v : ℤ} (hv : v ≤ c.B) : v ≤ c.lim.word := by
  have := c.B4; have := c.B_ge; omega
theorem Ctx.addr_lt (c : Ctx) {a : ℕ} (ha : (a : ℤ) ≤ c.B) : c.lim.Addr (a : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have hs := c.hl.space
  have h1 := c.B_ge
  have : c.B ≤ c.B ^ 3 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 3 := pow_le_pow_right₀ (by omega) (by norm_num)
  nlinarith
theorem Ctx.addr (c : Ctx) {r i : ℕ} (hr : r < 64) (hi : (i : ℤ) ≤ c.B) :
    c.lim.Addr (cell c.m r i : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have hs := c.hl.space
  have h1 := c.B_ge
  have hB := c.hB
  have : c.B ≤ c.B ^ 3 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 2 := pow_le_pow_right₀ (by omega) (by norm_num)
      _ ≤ c.B ^ 3 := pow_le_pow_right₀ (by omega) (by norm_num)
  have h2 : c.B * c.B ≤ c.B ^ 3 := by
    calc c.B * c.B = c.B ^ 2 := by ring
      _ ≤ c.B ^ 3 := pow_le_pow_right₀ (by omega) (by norm_num)
  simp only [cell, BASE]; push_cast
  nlinarith
theorem frame_bnd {B : ℤ} (args : List ℤ) (h : ∀ a ∈ args, 0 ≤ a ∧ a ≤ B) (hB : 0 ≤ B) :
    ∀ x, 0 ≤ frame args x ∧ frame args x ≤ B := by
  intro x
  simp only [frame]
  by_cases hx : x < args.length
  · rw [List.getD_eq_getElem _ _ hx]; exact h _ (List.getElem_mem hx)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, hB⟩
theorem frame_zero (x : ℕ) : frame [0] x = 0 := by
  rcases x with _ | x <;> rfl
@[simp] theorem frame_cons_zero (a : ℤ) (args : List ℤ) : frame (a :: args) 0 = a := rfl
@[simp] theorem frame_cons_succ (a : ℤ) (args : List ℤ) (i : ℕ) :
    frame (a :: args) (i + 1) = frame args i := rfl
theorem locs_update {B : ℤ} {l : ℕ → ℤ} (hl : ∀ x, 0 ≤ l x ∧ l x ≤ B) (y : ℕ) {v : ℤ}
    (hv0 : 0 ≤ v) (hvB : v ≤ B) : ∀ x, 0 ≤ Function.update l y v x ∧ Function.update l y v x ≤ B := by
  intro x
  simp only [Function.update_apply]
  split_ifs
  · exact ⟨hv0, hvB⟩
  · exact hl x
theorem MB.store {B : ℤ} {μ : ℕ → ℤ} (h : MB B μ) (a : ℕ) {v : ℤ} (hv0 : 0 ≤ v) (hvB : v ≤ B) :
    MB B (Function.update μ a v) := by
  intro x
  simp only [Function.update_apply]
  split_ifs
  · exact ⟨hv0, hvB⟩
  · exact h x
theorem Std.store_arr {c : Ctx} {μ : ℕ → ℤ} (h : Std c μ) {r i : ℕ} {v : ℤ} (hv0 : 0 ≤ v)
    (hvB : v ≤ c.B) : Std c (Function.update μ (cell c.m r i) v) := by
  refine ⟨h.1.store _ hv0 hvB, ?_⟩
  rw [Function.update_of_ne (by have := @cell_ge c.m r i; omega)]; exact h.2
theorem SpecP.call {c : Ctx} {P : Program} {h : ℕ} {body : Stmt} {args : List ℤ}
    {Pre : (ℕ → ℤ) → Prop} {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP c P h body args Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {argsE : List Expr} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : P[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hsafe : ∀ e ∈ argsE, e.Safe c.lim σ) (hvals : argsE.map (·.val σ) = args)
    (hargs : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) (hstd : Std c σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ μ' r, Std c μ' → 0 ≤ r → r ≤ c.B → Post σ.mem μ' r →
      Q ⟨Function.update σ.loc x r, μ'⟩)
    (hT : (argsE.map Expr.cost).sum + 3 + T σ.mem ≤ TT) :
    Ends c.lim P d (.call p (C 0 :: argsE) x) σ TT Q := by
  have := hs hargs (d + 1) σ.mem hd hstd hpre
  have hv : (C 0 :: argsE).map (·.val σ) = 0 :: args := by simp [hvals, C, Expr.val]
  rw [← hv] at this
  have hsafe' : ∀ e ∈ C 0 :: argsE, e.Safe c.lim σ := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · show ((0 : ℕ) : ℤ) ≤ c.lim.word
      have := c.B4; have := c.B_ge; push_cast; omega
    · exact hsafe e he
  refine Ends.call' (T σ.mem) hsafe' hp hd' (Ends.mono' this le_rfl ?_) ?_
  · rintro σ' ⟨h1, h2, h3, h4⟩
    exact hQ _ _ h1 h2 h3 h4
  · simp only [List.map_cons, List.sum_cons, C, Expr.cost]; omega
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA
open ForgetAlt BergeMatching.Core
variable {n : ℕ}
def addV (acc : List (Fin n)) (v : Fin n) : List (Fin n) := if v ∈ acc then acc else acc ++ [v]
def endpts (x : AugInstance n) : List (Fin n) := x.edges.flatMap (fun e => [e.1, e.2.1])
def vertsOf (x : AugInstance n) : List (Fin n) := (endpts x).foldl addV []
def n0 (x : AugInstance n) : ℕ := (vertsOf x).length
def rl (x : AugInstance n) (v : Fin n) : ℕ := (vertsOf x).idxOf v
theorem mem_foldl_addV (l acc : List (Fin n)) (v : Fin n) :
    v ∈ l.foldl addV acc ↔ v ∈ acc ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, addV, List.mem_cons]
    split_ifs with h
    · constructor
      · rintro (h' | h') <;> simp [h', h] <;> tauto
      · rintro (h' | h' | h') <;> [exact Or.inl h'; exact Or.inl (h' ▸ h); exact Or.inr h']
    · simp only [List.mem_append, List.mem_singleton]
      tauto
theorem mem_vertsOf_of_edge {x : AugInstance n} {e : Fin n × Fin n × Bool} (he : e ∈ x.edges) :
    e.1 ∈ vertsOf x ∧ e.2.1 ∈ vertsOf x := by
  simp only [vertsOf, mem_foldl_addV, List.not_mem_nil, false_or, endpts, List.mem_flatMap]
  exact ⟨⟨e, he, by simp⟩, ⟨e, he, by simp⟩⟩
theorem rl_lt {x : AugInstance n} {v : Fin n} (hv : v ∈ vertsOf x) : rl x v < n0 x :=
  List.idxOf_lt_length_of_mem hv
def x0 (x : AugInstance n) : AugInstance (n0 x) :=
  ⟨x.edges.attach.map (fun e =>
    (⟨rl x e.1.1, rl_lt (mem_vertsOf_of_edge e.2).1⟩, ⟨rl x e.1.2.1, rl_lt (mem_vertsOf_of_edge e.2).2⟩,
      e.1.2.2))⟩
def il (x : AugInstance n) (i : Fin (n0 x)) : Fin n := (vertsOf x)[i.1]'i.2
section ext
variable (x : AugInstance n)
def mE : ℕ := x.edges.length + 2 * n0 x
noncomputable def isFree (u : ℕ) : Prop :=
  ∃ h : u < n0 x, IsNeutral (x0 x).matching ⟨u, h⟩
def xu (e : ℕ) : ℕ :=
  match (x0 x).edges[e]? with
  | some d => d.1
  | none => if (e - x.edges.length) % 2 = 0 then 2 * n0 x else n0 x + (e - x.edges.length) / 2
def xv (e : ℕ) : ℕ :=
  match (x0 x).edges[e]? with
  | some d => d.2.1
  | none => if (e - x.edges.length) % 2 = 0 then n0 x + (e - x.edges.length) / 2
    else (e - x.edges.length) / 2
def xm (e : ℕ) : Bool :=
  match (x0 x).edges[e]? with
  | some d => d.2.2
  | none => (e - x.edges.length) % 2 = 1
noncomputable def xp (e : ℕ) : Prop :=
  e < x.edges.length ∨ (e < mE x ∧ isFree x ((e - x.edges.length) / 2))
def eV (N0 : ℕ) (k : ℕ) : ExtV (Fin N0) :=
  if h : k < 2 * N0 + 1 then extOfIdx ⟨k, h⟩ else .f
end ext
section dp
variable (x : AugInstance n)
abbrev G0 : SimpleGraph (Fin (n0 x)) := (x0 x).graph
abbrev M0 : (G0 x).Subgraph := (x0 x).matching
noncomputable def arcOf (e : Fin (n0 x) × Fin (n0 x) × Bool) : Option (Fin (n0 x) × Fin (n0 x)) :=
  open Classical in
  if abdArc (G0 x) (M0 x) (.orig e.1) (.orig e.2.1) then some (e.1, e.2.1)
  else if abdArc (G0 x) (M0 x) (.orig e.2.1) (.orig e.1) then some (e.2.1, e.1) else none
noncomputable def bridgeOf (e : Fin (n0 x) × Fin (n0 x) × Bool) : Option (Fin (n0 x) × Fin (n0 x)) :=
  open Classical in
  if HasAugPath (M0 x) ∧ InEc (G0 x) (M0 x) e.1 e.2.1 then some (e.1, e.2.1) else none
noncomputable def dpInst : DPInstance (n0 x) where
  arcs := (x0 x).edges.filterMap (arcOf x)
  sinkSet := open Classical in Finset.univ.filter (fun u => IsNeutral (M0 x) u)
  bridges := (x0 x).edges.filterMap (bridgeOf x)
noncomputable def dpWords : List ℤ := (n0 x : ℤ) :: dpInput (dpInst x)
end dp
def parOf (N0 : ℕ) (arr : ℕ → ℤ) : ExtV (Fin N0) → ExtV (Fin N0) :=
  fun v => eV N0 (arr (extIdx v)).toNat
def oriOf (N0 : ℕ) (ay az : ℕ → ℤ) : ExtV (Fin N0) → ExtV (Fin N0) × ExtV (Fin N0) :=
  fun v => (eV N0 (ay (extIdx v)).toNat, eV N0 (az (extIdx v)).toNat)
def setAlong {V : Type} [DecidableEq V] (p : ExtV V → ExtV V) : List V → ExtV V → ExtV V
  | a :: b :: rest => setAlong (Function.update p (.orig a) (.orig b)) (b :: rest)
  | _ => p
def modPar {V : Type} [DecidableEq V] (p : ExtV V → ExtV V) (D : List (List V × List V × V × V)) :
    ExtV V → ExtV V :=
  D.foldl (fun acc d => setAlong (setAlong acc d.1) d.2.1) p
noncomputable def pcG {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V)
    (ori : ExtV V → ExtV V × ExtV V) :
    ℕ → ExtV V → ExtV V → Parity → ExtV V × ExtV V → Option (List (ExtV V))
  | 0, _, _, _, _ => none
  | fuel + 1, s, t, θ, yz =>
    open Classical in
    if s = t then some [t]
    else if θ = alpha G M t then
      (pcG G M par ori fuel s (par t) θ.flip (ori (par t))).map (· ++ [t])
    else
      match pcG G M par ori fuel s yz.1 (rho G M s(yz.1, yz.2)) (ori yz.1),
          pcG G M par ori fuel t yz.2 (rho G M s(yz.1, yz.2)) (ori yz.2) with
      | some Y, some Z => some (Y ++ Z.reverse)
      | _, _ => none
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA
open Light ECL ForgetAlt BergeMatching.Core
def rEU : ℕ := 0
def rEV : ℕ := 1
def rEF : ℕ := 2
def rREL : ℕ := 3
def rINV : ℕ := 4
def rMATE : ℕ := 5
def rXU : ℕ := 6
def rXV : ℕ := 7
def rXM : ℕ := 8
def rXP : ℕ := 9
def rDEG : ℕ := 10
def rSTART : ℕ := 11
def rADJ : ℕ := 12
def rDE : ℕ := 16
def rDO : ℕ := 17
def rPAR : ℕ := 18
def rSTG : ℕ := 32
def rDEC : ℕ := 33
def rPAR2 : ℕ := 36
def rDS : ℕ := 37
def rDT : ℕ := 38
def rDY : ℕ := 39
def rDZ : ℕ := 40
def rORIY : ℕ := 41
def rORIZ : ℕ := 42
section phase1
variable (c : Ctx) {n : ℕ} (x : AugInstance n)
def initMem : ℕ → ℤ := memOf ((n : ℤ) :: augInput x)
def St1 (μ : ℕ → ℤ) : Prop :=
  μ 2 = n ∧ μ 3 = x.edges.length ∧ μ 4 = BASE c.m ∧ μ 5 = n0 x ∧ μ 6 = 2 * n0 x + 1 ∧
  μ 7 = mE x ∧
  (∀ i (hi : i < n0 x), ar c.m μ rINV i = ((il x ⟨i, hi⟩ : ℕ) : ℤ)) ∧
  (∀ v < n0 x, (ar c.m μ rMATE v = 0 ↔ isFree x v) ∧ ar c.m μ rMATE v ≤ n0 x ∧
    ∀ w : ℕ, ar c.m μ rMATE v = (w : ℤ) + 1 →
      ∃ (hv : v < n0 x) (hw : w < n0 x), (M0 x).Adj ⟨v, hv⟩ ⟨w, hw⟩) ∧
  (∀ e < mE x, ar c.m μ rXU e = xu x e ∧ ar c.m μ rXV e = xv x e ∧
    ar c.m μ rXM e = (if xm x e then 1 else 0) ∧
    (open Classical in ar c.m μ rXP e = if xp x e then 1 else 0)) ∧
  (∀ i < 2 * n0 x + 1, 0 ≤ ar c.m μ rSTART i ∧ 0 ≤ ar c.m μ rDEG i ∧
    ar c.m μ rSTART i + ar c.m μ rDEG i ≤ 2 * mE x ∧
    let l := (List.range (ar c.m μ rDEG i).toNat).map
      (fun k => (ar c.m μ rADJ ((ar c.m μ rSTART i).toNat + k)).toNat)
    l.Nodup ∧ ∀ e, e ∈ l ↔ (e < mE x ∧ xp x e ∧ (xu x e = i ∨ xv x e = i)))
def St2 (μ : ℕ → ℤ) : Prop :=
  St1 c x μ ∧
  (∀ i < 2 * n0 x + 1,
    ar c.m μ rDE i = enatCode (dist (G0 x) (M0 x) .even (eV (n0 x) i)) ∧
    ar c.m μ rDO i = enatCode (dist (G0 x) (M0 x) .odd (eV (n0 x) i))) ∧
  (∀ i < 2 * n0 x + 1, 0 ≤ ar c.m μ rPAR i ∧ ar c.m μ rPAR i ≤ 2 * n0 x) ∧
  IsABT (G0 x) (M0 x) (parOf (n0 x) (ar c.m μ rPAR))
def St3 (μ : ℕ → ℤ) : Prop :=
  St2 c x μ ∧ μ 8 = 0 ∧ μ 9 = (dpWords x).length ∧ μ 10 = 3 * n0 x + 1 ∧
  (∃ J : ℕ, μ 11 = J ∧ n0 x + 1 ≤ 2 ^ J ∧ 2 ^ J ≤ 2 * n0 x + 2) ∧
  (open Classical in μ 12 = if HasAugPath (M0 x) then 1 else 0) ∧
  ∀ a (ha : a < (dpWords x).length), ar c.m μ rSTG a = (dpWords x)[a]
end phase1
def clampDec (X : ℕ) (v : ℤ) : ℤ := if 0 ≤ v ∧ v < X then v else X
noncomputable def mu4 (m : ℕ) (μ3 : ℕ → ℤ) (out : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if a = 0 ∨ a = 1 ∨ (64 ≤ a ∧ a < 128) then 0
  else if h : ∃ k, k < (μ3 10).toNat ∧ a = cell m rDEC k then
    clampDec (2 ^ (μ3 11).toNat) (out (Classical.choose h))
  else μ3 a
section phase2
variable (c : Ctx) {n : ℕ} (x : AugInstance n)
def St4 (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)))
    (μ : ℕ → ℤ) : Prop :=
  St2 c x μ ∧ (dpInst x).IsDisjointFamily D ∧
  ∀ a (ha : a < (encDP D).length), ar c.m μ rDEC a = (encDP D)[a]
def St5 (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)))
    (μ : ℕ → ℤ) : Prop :=
  St4 c x D μ ∧ μ 14 = D.length ∧
  (∀ v, parOf (n0 x) (ar c.m μ rPAR2) v = modPar (parOf (n0 x) (ar c.m μ rPAR)) D v) ∧
  (∀ i < 2 * n0 x + 1, 0 ≤ ar c.m μ rPAR2 i ∧ ar c.m μ rPAR2 i ≤ 2 * n0 x) ∧
  ∀ k (hk : k < D.length),
    ar c.m μ rDY k = ((D[k].2.2.1 : ℕ) : ℤ) ∧ ar c.m μ rDZ k = ((D[k].2.2.2 : ℕ) : ℤ) ∧
    (∃ s, D[k].1.getLast? = some s ∧ ar c.m μ rDS k = ((s : ℕ) : ℤ)) ∧
    (∃ t, D[k].2.1.getLast? = some t ∧ ar c.m μ rDT k = ((t : ℕ) : ℤ))
def par2 (μ : ℕ → ℤ) : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x)) := parOf (n0 x) (ar c.m μ rPAR2)
def ori2 (μ : ℕ → ℤ) : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x)) × ExtV (Fin (n0 x)) :=
  oriOf (n0 x) (ar c.m μ rORIY) (ar c.m μ rORIZ)
def MIEok (μ : ℕ → ℤ) : Prop :=
  (∀ i < 2 * n0 x + 1, 0 ≤ ar c.m μ rORIY i ∧ ar c.m μ rORIY i ≤ 2 * n0 x ∧
    0 ≤ ar c.m μ rORIZ i ∧ ar c.m μ rORIZ i ≤ 2 * n0 x) ∧
  ∀ v : ExtV (Fin (n0 x)), (∃ e, IsIncoming (G0 x) (M0 x) (par2 c x μ) v e) →
    IsMIE (G0 x) (M0 x) (par2 c x μ) v s((ori2 c x μ v).1, (ori2 c x μ v).2) ∧
    ¬ InSubtree (G0 x) (M0 x) (par2 c x μ) v (ori2 c x μ v).1 ∧
    InSubtree (G0 x) (M0 x) (par2 c x μ) v (ori2 c x μ v).2
noncomputable def pcCall (μ : ℕ → ℤ) (fuel k : ℕ) : Option (List (ExtV (Fin (n0 x)))) :=
  pcG (G0 x) (M0 x) (par2 c x μ) (ori2 c x μ) fuel (eV (n0 x) (ar c.m μ rDS k).toNat)
    (eV (n0 x) (ar c.m μ rDT k).toNat) .odd
    (eV (n0 x) (ar c.m μ rDY k).toNat, eV (n0 x) (ar c.m μ rDZ k).toNat)
def unOrig : ExtV (Fin (n0 x)) → Option (Fin n)
  | .orig w => some (il x w)
  | _ => none
end phase2
def HasBodies (P : Program) (bs : List (ℕ × Stmt)) : Prop := ∀ p ∈ bs, P[p.1]? = some p.2
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA
open Light ECL ForgetAlt BergeMatching.Core
def InRange (bs : List (ℕ × Stmt)) (lo hi : ℕ) : Prop := ∀ p ∈ bs, lo ≤ p.1 ∧ p.1 < hi
def S_IN (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 10 20 ∧ ∃ (CC : ℕ) (body : Stmt), (10, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      SpecP0 c P 8 body [] (fun μ => μ = initMem x) (fun _ => CC * (c.m + 1))
        (fun _ μ' _ => Std c μ' ∧ St1 c x μ')
def S_CD (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 20 40 ∧ ∃ (CC : ℕ) (body : Stmt), (20, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      SpecP c P 8 body [] (St1 c x) (fun _ => CC * (c.m + 1) * (Nat.log 2 c.n + 1))
        (fun μ μ' _ => St2 c x μ' ∧
          Same c [20, 21, 22, 23, 24, 25, 26, 27] ((List.range 16).map (· + 16)) (fun _ => False) μ μ')
def S_ABD (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 40 50 ∧ ∃ (CC : ℕ) (body : Stmt), (40, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      SpecP c P 8 body [] (St2 c x) (fun _ => CC * (c.m + 1))
        (fun μ μ' _ => St3 c x μ' ∧
          Same c [8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33, 34, 35] [32, 34, 35] (fun _ => False) μ μ')
def S_PARSE (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 50 60 ∧ ∃ (CC : ℕ) (body : Stmt), (50, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      ∀ D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)),
      SpecP c P 8 body [] (St4 c x D) (fun _ => CC * (c.m + 1))
        (fun μ μ' _ => St5 c x D μ' ∧
          Same c [14, 36, 37, 38, 39] [36, 37, 38, 39, 40] (fun _ => False) μ μ')
def S_MIE (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 60 80 ∧ ∃ (CC : ℕ) (body : Stmt), (60, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      ∀ D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)),
      SpecP c P 8 body []
        (fun μ => St5 c x D μ ∧ IsABT (G0 x) (M0 x) (par2 c x μ))
        (fun _ => CC * (c.m + 1) * (Nat.log 2 c.n + 1))
        (fun μ μ' _ => MIEok c x μ' ∧
          Same c [40, 41, 42, 43, 44, 45, 46, 47] ((List.range 12).map (· + 41)) (fun _ => False) μ μ')
def S_EMIT (bs : List (ℕ × Stmt)) : Prop :=
  InRange bs 80 100 ∧ ∃ (CC : ℕ) (body : Stmt), (80, body) ∈ bs ∧
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
      HasBodies P bs →
      ∀ (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)))
        (Ls : List (List (ExtV (Fin (n0 x))))),
      SpecP c P (8 * c.m + 16) body []
        (fun μ => St5 c x D μ ∧ MIEok c x μ ∧ Ls.length = D.length ∧
          (∀ k (hk : k < Ls.length), ∃ fuel, pcCall c x μ fuel k = some Ls[k]) ∧
          (Ls.map List.length).sum ≤ n0 x ∧ (∀ L ∈ Ls, ∀ v ∈ L, ∃ w, v = .orig w))
        (fun _ => CC * (c.m + 1))
        (fun μ μ' _ => μ' 4 = μ 4 ∧
          ∀ a (ha : a < (encPaths (Ls.map (·.filterMap (unOrig x)))).length),
            μ' (3 * c.m + 2 + a) = (encPaths (Ls.map (·.filterMap (unOrig x))))[a])
def M_extRep : Prop :=
  ∀ {n : ℕ} (x : AugInstance n), x.Valid →
    (∀ i j, i < 2 * n0 x + 1 → j < 2 * n0 x + 1 →
      ((extGraph (G0 x) (M0 x)).Adj (eV (n0 x) i) (eV (n0 x) j) ↔
        ∃ e < mE x, xp x e ∧ ((xu x e = i ∧ xv x e = j) ∨ (xu x e = j ∧ xv x e = i)))) ∧
    (∀ e < mE x, xp x e → xu x e < 2 * n0 x + 1 ∧ xv x e < 2 * n0 x + 1 ∧ xu x e ≠ xv x e ∧
      (xm x e = true ↔ s(eV (n0 x) (xu x e), eV (n0 x) (xv x e)) ∈ extMatching (G0 x) (M0 x))) ∧
    (∀ e e', e < mE x → e' < mE x → xp x e → xp x e' →
      s(xu x e, xv x e) = s(xu x e', xv x e') → e = e')
def M_hasAug : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    (HasAugPath M ↔ ∃ u, IsNeutral M u ∧ dist G M .odd (.orig u) < ⊤)
def M_freeDist : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ u, IsNeutral M u → dist G M .even (.orig u) = 2 ∧ 3 ≤ dist G M .odd (.orig u)
def M_dpValid : Prop := ∀ {n : ℕ} (x : AugInstance n), x.Valid → (dpInst x).Valid
def M_dpIff : Prop :=
  ∀ {n : ℕ} (x : AugInstance n), x.Valid → HasAugPath (M0 x) →
    ∀ d, (dpInst x).IsDoublePath d ↔ IsDoublePathABD (G0 x) (M0 x) (InEc (G0 x) (M0 x)) d
def M_sizes : Prop :=
  ∀ {n : ℕ} (x : AugInstance n), x.Valid →
    (dpInst x).arcs.length + (dpInst x).bridges.length ≤ x.edges.length ∧ n0 x ≤ n ∧
      n0 x ≤ 2 * x.edges.length
def M_modPar : Prop :=
  ∀ {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ (B : V → V → Prop) (par : ExtV V → ExtV V), IsABT G M par →
    ∀ D, IsDisjointDPFamilyABD G M B D →
      IsABT G M (modPar par D) ∧ ∀ d ∈ D, RespectsDP (modPar par D) d
def M_rootFree : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ (B : V → V → Prop) (par : ExtV V → ExtV V), IsABT G M par →
    ∀ (y : V) (P : List V) (s : V), IsH0PathToU G M y P → RespectsPath par (P.map .orig) →
      P.getLast? = some s → rootFree G M par (.orig y) = .orig s
def M_pcMirror : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ (par : ExtV V → ExtV V) (mie : ExtV V → Sym2 (ExtV V)) (ori : ExtV V → ExtV V × ExtV V),
      IsABT G M par → MIEChoice G M par mie →
      (∀ t, (∃ e, IsIncoming G M par t e) → mie t = s((ori t).1, (ori t).2) ∧
        ¬ InSubtree G M par t (ori t).1 ∧ InSubtree G M par t (ori t).2) →
      ∀ (s t : ExtV V) (θ : Parity) (y z : ExtV V), θ ≠ alpha G M t →
        ¬ InSubtree G M par t y → InSubtree G M par t z → vlevelE G M s(y, z) < ⊤ →
        ∀ fuel, pathConstruction G M par mie fuel s t θ s(y, z) = pcG G M par ori fuel s t θ (y, z)
def M_relabel : Prop :=
  ∀ {n : ℕ} (x : AugInstance n), x.Valid → ∀ A0 : List (List (Fin (n0 x))),
    (IsDisjointSAPFamily (M0 x) A0 → IsDisjointSAPFamily x.matching (A0.map (List.map (il x)))) ∧
    (IsMaximalSAPFamily (M0 x) A0 → IsMaximalSAPFamily x.matching (A0.map (List.map (il x))))
def M_noAug : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (M : G.Subgraph), ¬ HasAugPath M → IsMaximalSAPFamily M []
def M_encDP : Prop :=
  ∀ {N : ℕ} (I : DPInstance N) (D : List (List (Fin N) × List (Fin N) × Fin N × Fin N)),
    I.IsDisjointFamily D → (encDP D).length ≤ 3 * N + 1 ∧ ∀ w ∈ encDP D, 0 ≤ w ∧ w ≤ N
def M_sapSum : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} (M : G.Subgraph) (A : List (List (Fin N))),
    IsDisjointSAPFamily M A → (A.map List.length).sum ≤ N
open EndStatement ThreeSumApsp.WordRam in
def kof (s : ℕ) : ℕ := Nat.log 2 (2 ^ 42 * s ^ 3) + 1
def stagedWords (m : ℕ) (μ : ℕ → ℤ) : List ℤ :=
  List.ofFn (fun a : Fin (μ 9).toNat => μ (cell m rSTG a))
open EndStatement ThreeSumApsp.WordRam in
def S_EMU (emu : List Instr → ℕ → List Instr) : Prop :=
  ∀ A : List Instr, ∃ Ce c0 : ℕ, ∀ (E0 : ℕ) (code : List Instr), CodeAt code E0 (emu A E0) →
    ∀ (W nn mm : ℕ) (μ3 : ℕ → ℤ) (m1 : ℤ → BitVec W),
      c0 * (Nat.log2 (nn + mm + 2) + 1) ≤ W →
      (∀ a, 0 ≤ μ3 a ∧ μ3 a ≤ 2 ^ 20 * ((nn + mm + 2 : ℕ) : ℤ)) →
      μ3 2 = nn → μ3 3 = mm → μ3 4 = BASE mm → (μ3 8 = 0 ∨ μ3 8 = 1) →
      μ3 9 ≤ 8 * ((nn + mm + 2 : ℕ) : ℤ) → μ3 10 ≤ 8 * ((nn + mm + 2 : ℕ) : ℤ) →
      2 ^ (μ3 11).toNat ≤ 8 * (nn + mm + 2) →
      (∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) → m1 a = wd W (μ3 a)) →
      (∀ a : ℤ, (2 ^ kof (nn + mm + 2) : ℤ) ≤ a ∨ 2 * a ≤ -(2 ^ kof (nn + mm + 2) : ℤ) → m1 a = 0) →
      m1 (-1) = 0 →
      (μ3 8 = 1 → ∃ t ≤ c0, ∃ m2, exec code t E0 m1 = some (true, m2) ∧
        ∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) → m2 a = m1 a) ∧
      (μ3 8 = 0 → ∀ (tA : ℕ) (vA : Bool) (mA : ℤ → BitVec (W - kof (nn + mm + 2))),
        exec A tA 0 (loadWords (W - kof (nn + mm + 2)) (stagedWords mm μ3)) = some (vA, mA) →
        ∃ t ≤ Ce * tA + c0 * ((μ3 9).toNat + (μ3 10).toNat * ((μ3 11).toNat + 1) +
            Nat.log2 (nn + mm + 2) + 1),
          ∃ m2, Steps code t ⟨E0, m1⟩ ⟨0, m2⟩ ∧
            (∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) →
              m2 a = wd W (mu4 mm μ3 (fun k => (mA ((μ3 9).toNat + k : ℕ)).toInt) a)) ∧
            m2 (-1) = wd W 1 ∧ m2 (-2) = m1 (-2))
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA
open Light ECL ForgetAlt BergeMatching.Core
def M_final : Prop :=
  ∀ (c : Ctx) {n : ℕ} (x : AugInstance n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
    ∀ (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))) (μ : ℕ → ℤ),
      St5 c x D μ → MIEok c x μ →
      ∃ Ls : List (List (ExtV (Fin (n0 x)))),
        Ls.length = D.length ∧
        (∀ k (hk : k < Ls.length), ∃ fuel, pcCall c x μ fuel k = some Ls[k]) ∧
        (Ls.map List.length).sum ≤ n0 x ∧ (∀ L ∈ Ls, ∀ v ∈ L, ∃ w, v = .orig w) ∧
        IsDisjointSAPFamily x.matching (Ls.map (·.filterMap (unOrig x))) ∧
        ((dpInst x).IsMaximalFamily D →
          IsMaximalSAPFamily x.matching (Ls.map (·.filterMap (unOrig x))))
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA
open Light ECL ForgetAlt BergeMatching.Core
def mainBody : Stmt :=
  .ite (.lt (V 0) (C 1)) (.call 1 [C 0] 1) (.call 2 [C 0] 1)
def phase1Body : Stmt :=
  .ite (.lt (ldE (C 1)) (C 1))
    (.seq (.store (C 2) (C 0)) (.store (C 8) (C 1)))
    (.seq (.call 10 [C 0] 1) (.seq (.call 20 [C 0] 1) (.call 40 [C 0] 1)))
def phase2Body : Stmt :=
  .seq (.call 50 [C 0] 1) (.seq (.call 60 [C 0] 1) (.call 80 [C 0] 1))
def bOf (n m : ℕ) : ℤ := 1024 * ((n : ℤ) + m + 2)
noncomputable def limOf (n m : ℕ) : Limits :=
  ⟨4096 * bOf n m ^ 4, 2 ^ kof (n + m + 2), 16 * (m + 2)⟩
def T_phase1 : Prop :=
  ∀ bsIN bsCD bsABD : List (ℕ × Stmt), S_IN bsIN → S_CD bsCD → S_ABD bsABD →
    ∃ K1 : ℕ, ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length →
      1 ≤ c.m → P[0]? = some mainBody → P[1]? = some phase1Body →
      HasBodies P bsIN → HasBodies P bsCD → HasBodies P bsABD →
      Ends c.lim P 0 (mainStmt 0) ⟨frame [0, 0, 0], initMem x⟩
        (K1 * (c.m + 1) * (Nat.log 2 c.n + 1))
        (fun σ' => Std c σ'.mem ∧ St3 c x σ'.mem)
def T_skip : Prop :=
  ∀ (lim : Limits) (P : Program) {n : ℕ} (x : AugInstance n), x.edges.length = 0 →
    2 ≤ lim.depth → 9 ≤ lim.space → 200 ≤ lim.word → (n : ℤ) ≤ lim.word →
    P[0]? = some mainBody → P[1]? = some phase1Body →
    Ends lim P 0 (mainStmt 0) ⟨frame [0, 0, 0], initMem x⟩ 100
      (fun σ' => σ'.mem 2 = 0 ∧ σ'.mem 8 = 1)
def T_mu4 : Prop :=
  ∀ (c : Ctx) {n : ℕ} (x : AugInstance n), x.Valid → c.m = x.edges.length → 1 ≤ c.m →
    ∀ (μ3 : ℕ → ℤ) (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)))
      (out : ℕ → ℤ), Std c μ3 → St3 c x μ3 → (dpInst x).IsDisjointFamily D →
      (∀ i (h : i < (encDP D).length), out i = (encDP D)[i]) →
      Std c (mu4 c.m μ3 out) ∧ St4 c x D (mu4 c.m μ3 out)
def T_phase2 : Prop :=
  ∀ bsPARSE bsMIE bsEMIT : List (ℕ × Stmt), S_PARSE bsPARSE → S_MIE bsMIE → S_EMIT bsEMIT →
    ∃ K2 : ℕ, ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length →
      1 ≤ c.m → P[0]? = some mainBody → P[2]? = some phase2Body →
      HasBodies P bsPARSE → HasBodies P bsMIE → HasBodies P bsEMIT →
      ∀ (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))) (μ : ℕ → ℤ),
        Std c μ → St4 c x D μ →
        Ends c.lim P 0 (mainStmt 0) ⟨frame [0, 1, 0], μ⟩
          (K2 * (c.m + 1) * (Nat.log 2 c.n + 1))
          (fun σ' => ∃ A : List (List (Fin c.n)),
            IsDisjointSAPFamily x.matching A ∧
            ((dpInst x).IsMaximalFamily D → IsMaximalSAPFamily x.matching A) ∧
            (encPaths A).length ≤ 4 * (c.n + c.m) + 4 ∧
            ∀ a (ha : a < (encPaths A).length), σ'.mem (3 * c.m + 2 + a) = (encPaths A)[a])
end ForgetAlt.FA
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler
open EndStatement (Instr exec loadWords)
variable {W : ℕ}
theorem exec_of_steps_exec {P : List Instr} :
    ∀ {n t : ℕ} {c c' : Cfg W} {r : Bool × (ℤ → BitVec W)}, Steps P n c c' →
      exec P t c'.pc c'.mem = some r → exec P (n + t) c.pc c.mem = some r
  | 0, t, c, c', r, h, he => by
    cases h
    simpa using he
  | n + 1, t, c, c', r, ⟨c₁, h1, h2⟩, he => by
    have := exec_of_steps_exec h2 he
    rw [show n + 1 + t = (n + t) + 1 by omega, exec_succ_of_step h1]
    exact this
theorem exec_accept {P : List Instr} {pc : ℕ} {m : ℤ → BitVec W} (h : P.getD pc .reject = .accept) :
    exec P 1 pc m = some (true, m) := by
  simp only [exec]
  rw [h]
def router (R E0 : ℕ) : List Instr :=
  [.sub cD cZERO cARG1, .bltz cD (R + 5), .sub cD cZERO 8, .bltz cD (R + 5), .bltz cNEG E0, .accept]
def Rpos (P : Program) : ℕ := (compileProgram P 0 false).length
def pre (P : Program) : List Instr :=
  (compileProgram P 0 false).set (tailPos (frameSize P) + 1) (.bltz cNEG (Rpos P))
def Bcode (P : Program) (emu : List Instr → ℕ → List Instr) (A : List Instr) : List Instr :=
  pre P ++ router (Rpos P) (Rpos P + 6) ++ emu A (Rpos P + 6)
theorem tail_lt (P : Program) : tailPos (frameSize P) + 1 < Rpos P := by
  have h := Comp.codeAt_accept P 0
  by_contra hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold Rpos at hc; omega)] at h
  simp at h
theorem pre_length (P : Program) : (pre P).length = Rpos P := by simp [pre, Rpos]
theorem getD_pre_lt {P : Program} {pc : ℕ} (hpc : pc < Rpos P) (emu : List Instr → ℕ → List Instr)
    (A : List Instr) : (Bcode P emu A).getD pc .reject = (pre P).getD pc .reject := by
  simp only [Bcode, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by rw [pre_length]; exact hpc)]
theorem steps_B {P : Program} (emu : List Instr → ℕ → List Instr) (A : List Instr) {n : ℕ}
    {c c' : Cfg W} (h : Steps (compileProgram P 0 false) n c c') : Steps (Bcode P emu A) n c c' := by
  refine Comp.steps_patch (fun pc => ?_) h
  by_cases hpc : pc < Rpos P
  · rw [getD_pre_lt hpc]
    by_cases he : pc = tailPos (frameSize P) + 1
    · subst he
      exact Or.inr (Or.inl (Comp.codeAt_accept P 0))
    · left
      simp only [pre, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (Ne.symm he)]
  · right; right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold Rpos at hpc; omega)]
    rfl
theorem getD_jump (P : Program) (emu : List Instr → ℕ → List Instr) (A : List Instr) :
    (Bcode P emu A).getD (tailPos (frameSize P) + 1) .reject = .bltz cNEG (Rpos P) := by
  rw [getD_pre_lt (tail_lt P)]
  simp only [pre, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by have := tail_lt P; unfold Rpos at this; exact this)]
  rfl
theorem codeAt_router (P : Program) (emu : List Instr → ℕ → List Instr) (A : List Instr) :
    CodeAt (Bcode P emu A) (Rpos P) (router (Rpos P) (Rpos P + 6)) := by
  unfold CodeAt Bcode
  rw [List.append_assoc, List.drop_append_of_le_length (by rw [pre_length]),
    List.drop_eq_nil_of_le (by rw [pre_length]), List.nil_append]
  exact List.prefix_append _ _
theorem codeAt_emu (P : Program) (emu : List Instr → ℕ → List Instr) (A : List Instr) :
    CodeAt (Bcode P emu A) (Rpos P + 6) (emu A (Rpos P + 6)) := by
  unfold CodeAt Bcode
  have : (pre P ++ router (Rpos P) (Rpos P + 6)).length = Rpos P + 6 := by
    simp [pre_length, router]
  rw [List.drop_left' this]
theorem inRange_small {v : ℤ} (hW : 3 ≤ W) (h : |v| ≤ 2) : ThreeSumApsp.WordRam.InRange W v := by
  have : (8 : ℤ) ≤ 2 ^ W := by
    have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hW
    simpa using this
  unfold ThreeSumApsp.WordRam.InRange
  constructor <;> [skip; skip] <;> (rw [abs_le] at h; omega)
theorem steps_jump {P : Program} (emu : List Instr → ℕ → List Instr) (A : List Instr)
    {m : ℤ → BitVec W} (hW : 3 ≤ W) (hneg : m cNEG = wd W (-1)) :
    Steps (Bcode P emu A) 1 ⟨tailPos (frameSize P) + 1, m⟩ ⟨Rpos P, m⟩ := by
  refine ⟨⟨Rpos P, m⟩, ?_, rfl⟩
  simp only [step]
  rw [getD_jump]
  dsimp only
  rw [hneg, toInt_wd (inRange_small (v := -1) hW (by norm_num))]
  simp
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler
open EndStatement (Instr exec loadWords)
variable {W : ℕ} {P : Program} {emu : List Instr → ℕ → List Instr} {A : List Instr}
theorem router_accept (P : Program) (emu : List Instr → ℕ → List Instr) (A : List Instr) :
    (Bcode P emu A).getD (Rpos P + 5) .reject = .accept :=
  (codeAt_router P emu A).tail.tail.tail.tail.tail.head
theorem router_phase2 {m : ℤ → BitVec W} (hW : 3 ≤ W) (h1 : m cARG1 = wd W 1)
    (hz : m cZERO = wd W 0) :
    ∃ m', exec (Bcode P emu A) 3 (Rpos P) m = some (true, m') ∧ ∀ a, a ≠ cD → m' a = m a := by
  have c0 := codeAt_router P emu A
  have s1 := steps_sub c0 hz h1
  have s2 := steps_bltz c0.tail (Function.update_self cD _ m) (inRange_small (v := 0 - 1) hW (by norm_num))
  rw [if_pos (by norm_num)] at s2
  have e := exec_of_steps_exec (t := 1) (s1.trans s2) (exec_accept (router_accept P emu A))
  exact ⟨_, e, fun a ha => Function.update_of_ne ha _ _⟩
theorem router_skip {m : ℤ → BitVec W} (hW : 3 ≤ W) (h1 : m cARG1 = wd W 0)
    (h8 : m 8 = wd W 1) (hz : m cZERO = wd W 0) :
    ∃ m', exec (Bcode P emu A) 5 (Rpos P) m = some (true, m') ∧ ∀ a, a ≠ cD → m' a = m a := by
  have c0 := codeAt_router P emu A
  have s1 := steps_sub c0 hz h1
  have s2 := steps_bltz c0.tail (Function.update_self cD _ m) (inRange_small (v := 0 - 0) hW (by norm_num))
  rw [if_neg (by norm_num)] at s2
  have s3 := steps_sub (m := Function.update m cD (wd W (0 - 0))) c0.tail.tail
    (by rw [Function.update_of_ne (by simp [cD, cZERO])]; exact hz)
    (by rw [Function.update_of_ne (by simp [cD])]; exact h8)
  have s4 := steps_bltz c0.tail.tail.tail (Function.update_self cD _ (Function.update m cD (wd W (0 - 0))))
    (inRange_small (v := 0 - 1) hW (by norm_num))
  rw [if_pos (by norm_num)] at s4
  have e := exec_of_steps_exec (t := 1) (((s1.trans s2).trans s3).trans s4)
    (exec_accept (router_accept P emu A))
  refine ⟨_, e, fun a ha => ?_⟩
  show Function.update (Function.update m cD _) cD _ a = m a
  rw [Function.update_of_ne ha, Function.update_of_ne ha]
theorem router_run {m : ℤ → BitVec W} (hW : 3 ≤ W) (h1 : m cARG1 = wd W 0)
    (h8 : m 8 = wd W 0) (hz : m cZERO = wd W 0) (hn : m cNEG = wd W (-1)) :
    ∃ m', Steps (Bcode P emu A) 5 ⟨Rpos P, m⟩ ⟨Rpos P + 6, m'⟩ ∧ ∀ a, a ≠ cD → m' a = m a := by
  have c0 := codeAt_router P emu A
  have s1 := steps_sub c0 hz h1
  have s2 := steps_bltz c0.tail (Function.update_self cD _ m) (inRange_small (v := 0 - 0) hW (by norm_num))
  rw [if_neg (by norm_num)] at s2
  have s3 := steps_sub (m := Function.update m cD (wd W (0 - 0))) c0.tail.tail
    (by rw [Function.update_of_ne (by simp [cD, cZERO])]; exact hz)
    (by rw [Function.update_of_ne (by simp [cD])]; exact h8)
  have s4 := steps_bltz c0.tail.tail.tail (Function.update_self cD _ (Function.update m cD (wd W (0 - 0))))
    (inRange_small (v := 0 - 0) hW (by norm_num))
  rw [if_neg (by norm_num)] at s4
  have s5 := steps_bltz (m := Function.update (Function.update m cD (wd W (0 - 0))) cD (wd W (0 - 0))) c0.tail.tail.tail.tail
    (by rw [Function.update_of_ne (by simp [cD, cNEG]), Function.update_of_ne (by simp [cD, cNEG])]
        exact hn)
    (inRange_small (v := -1) hW (by norm_num))
  rw [if_pos (by norm_num)] at s5
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5, fun a ha => ?_⟩
  show Function.update (Function.update m cD _) cD _ a = m a
  rw [Function.update_of_ne ha, Function.update_of_ne ha]
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler
theorem log2_eq (s : ℕ) : Nat.log2 s = Nat.log 2 s := Nat.log2_eq_log_two
theorem lt_pow_L (s : ℕ) : s < 2 ^ (Nat.log2 s + 1) := by
  rw [log2_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) s
theorem pow_le_W {a L b W : ℕ} (h : a ≤ b * L) (hW : b * L ≤ W) : 2 ^ a ≤ 2 ^ W :=
  Nat.pow_le_pow_right (by norm_num) (h.trans hW)
theorem K_gt (s : ℕ) : 2 ^ 42 * s ^ 3 < 2 ^ kof s := by
  unfold kof; exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem kof_le {s : ℕ} (hs : 1 ≤ s) : kof s ≤ 43 + 3 * (Nat.log2 s + 1) := by
  unfold kof
  have h1 : 2 ^ Nat.log 2 (2 ^ 42 * s ^ 3) ≤ 2 ^ 42 * s ^ 3 :=
    Nat.pow_log_le_self 2 (by positivity)
  have h2 : s ^ 3 < (2 ^ (Nat.log2 s + 1)) ^ 3 := Nat.pow_lt_pow_left (lt_pow_L s) (by norm_num)
  have h3 : 2 ^ Nat.log 2 (2 ^ 42 * s ^ 3) < 2 ^ (42 + 3 * (Nat.log2 s + 1)) := by
    rw [pow_add, pow_mul']; exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
  omega
section fits
variable {P : Program} (hF : frameSize P ≤ 2 ^ 20) (hD : dispPos P false ≤ 2 ^ 20)
include hF hD
omit hD in
theorem stackCells_le (n m : ℕ) : stackCells P (limOf n m) ≤ 2 ^ 26 * (n + m + 2) := by
  unfold stackCells limOf mainFrame
  simp only
  have : (frameSize P + 1) * (16 * (m + 2) + 1) ≤ (2 ^ 20 + 1) * (16 * (n + m + 2) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith
theorem lowCell_le (n m : ℕ) : lowCell P false (limOf n m) ≤ 2 ^ 27 * (n + m + 2) := by
  unfold lowCell
  have := stackCells_le hF n m
  apply max_le <;> omega
theorem fits_of {n m W : ℕ} (hW : 200 * (Nat.log2 (n + m + 2) + 1) ≤ W) :
    Fits W (limOf n m) (dispPos P false) (stackCells P (limOf n m)) := by
  set s := n + m + 2 with hs
  set L := Nat.log2 s + 1
  have hsL : s < 2 ^ L := lt_pow_L s
  have hL : 1 ≤ L := by omega
  have hs1 : 1 ≤ s := by omega
  have hWL : 200 * L ≤ W := hW
  have hpow : ∀ a, a ≤ 200 * L → (2 : ℤ) ^ a ≤ 2 ^ W := fun a ha => by
    exact_mod_cast pow_le_W ha hWL
  have h4 : s ^ 4 < 2 ^ (4 * L) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left hsL (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    show 2 * (2 * (4096 * bOf n m ^ 4) + 2) < (2 : ℤ) ^ W
    have e : bOf n m = ((1024 * s : ℕ) : ℤ) := by simp only [bOf, hs]; push_cast; try ring
    rw [e]
    have : 2 * (2 * (4096 * (1024 * s) ^ 4) + 2) < 2 ^ (55 + 4 * L) := by
      rw [pow_add]; nlinarith [Nat.one_le_pow 4 s hs1]
    have h' := hpow (55 + 4 * L) (by omega)
    have : ((2 * (2 * (4096 * (1024 * s) ^ 4) + 2) : ℕ) : ℤ) < ((2 ^ (55 + 4 * L) : ℕ) : ℤ) :=
      by exact_mod_cast this
    push_cast at this ⊢
    linarith
  · 
    show 2 * ((2 ^ kof s : ℕ) : ℤ) < 2 ^ W
    have hk := kof_le hs1
    have : 2 * 2 ^ kof s < 2 ^ (45 + 3 * L) := by
      calc 2 * 2 ^ kof s = 2 ^ (kof s + 1) := by ring
        _ < 2 ^ (45 + 3 * L) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h' := hpow (45 + 3 * L) (by omega)
    have : ((2 * 2 ^ kof s : ℕ) : ℤ) < ((2 ^ (45 + 3 * L) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  · have hst := stackCells_le hF n m
    have : 2 * (2 * stackCells P (limOf n m)) < 2 ^ (28 + L) := by
      rw [pow_add]; nlinarith
    have h' := hpow (28 + L) (by omega)
    have : ((2 * (2 * stackCells P (limOf n m)) : ℕ) : ℤ) < ((2 ^ (28 + L) : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  · have : 2 * dispPos P false < 2 ^ 22 := by omega
    have h' := hpow 22 (by omega)
    have : ((2 * dispPos P false : ℕ) : ℤ) < ((2 ^ 22 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this
    linarith
theorem lowCell_lt_K (n m : ℕ) : 2 * lowCell P false (limOf n m) < 2 ^ kof (n + m + 2) := by
  have h1 := lowCell_le hF hD n m
  have h2 := K_gt (n + m + 2)
  have : n + m + 2 ≤ (n + m + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega
end fits
theorem limOK (n m : ℕ) : LimOK (limOf n m) (bOf n m) where
  one_le := by unfold bOf; omega
  space := by
    show (4096 : ℤ) * bOf n m ^ 3 < ((2 ^ kof (n + m + 2) : ℕ) : ℤ)
    have h : ((2 ^ 42 * (n + m + 2) ^ 3 : ℕ) : ℤ) < ((2 ^ kof (n + m + 2) : ℕ) : ℤ) :=
      Nat.cast_lt.2 (K_gt (n + m + 2))
    have e : (4096 : ℤ) * bOf n m ^ 3 = ((2 ^ 42 * (n + m + 2) ^ 3 : ℕ) : ℤ) := by
      unfold bOf; push_cast; ring
    rw [e]; exact h
  word := le_refl _
end ForgetAlt.FA.Glue
end


