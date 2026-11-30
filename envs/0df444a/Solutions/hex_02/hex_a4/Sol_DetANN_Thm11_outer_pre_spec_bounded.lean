-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_spec_bounded
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T11:15:21.48872+00:00
-- url     : https://prove2.me/submissions/1900512e-0ced-4bcb-ba36-64333ca40ce1

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy
import Definitions.hex_77.hex_9c.Def_DetANN_TupleFamily
import Theorems.hex_d8.hex_dd.Thm_DetANN_theorem_3_2_greedy
import Theorems.hex_79.hex_8d.Thm_DetANN_sylvester_hadamard
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_6c.hex_bb.Thm_PNormRegLib_bounded_run
import Theorems.hex_d8.hex_a0.Thm_PNormRegLib_sim_exec
import Theorems.hex_e9.hex_b1.Thm_PNormRegLib_sim_halt
import Theorems.hex_9f.hex_2a.Thm_DetANN_Thm11_outer_pre_stage_abc

namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Supplement
end DetANN.Supplement
namespace DetANN.Thm11
end DetANN.Thm11

-- ===== QP_Work =====
open PNormReg PNormRegLib SmaleNinth

namespace DetANN.HPIM.QP

lemma RAMStep_eq {R : RAMProgram} {s : RAMConfig} {i : RAMInstr} (h : R[s.pc]? = some i) :
    RAMStep R s = coreExec i s := by
  simp only [RAMStep, h]
  cases i <;> rfl

lemma core_get {P : Program} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, List.getElem?_map, h]

lemma step_eq_exec (P : Program) (ω : ℕ → Bool) (s : State) (ins : Instr)
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s := by
  cases ins with
  | core i => simp [step, exec, hh, h, RAMStep_eq (core_get h)]
  | _ => simp [step, exec, hh, h]

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (n : ℕ) :
    run P s ω (n + 1) = run P (step P ω s) ω n := by
  simp [run, Function.iterate_succ_apply]

lemma run_zero (P : Program) (s : State) (ω : ℕ → Bool) : run P s ω 0 = s := rfl

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (a b : ℕ) :
    run P s ω (a + b) = run P (run P s ω a) ω b := by
  simp only [run]; rw [add_comm, Function.iterate_add_apply]

lemma run_exec {P : Program} {s : State} {ω : ℕ → Bool} {n : ℕ} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) :
    run P s ω (n + 1) = run P (exec ω ins s) ω n := by
  rw [run_succ, step_eq_exec P ω s ins hh h]

end DetANN.HPIM.QP

-- ===== PP_Ladder =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP

/-- One step of a host `Q` through instruction `i` of an embedded block. -/
lemma run_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {ω : ℕ → Bool} {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i)
    (hB : B[i]? = some ins) : run Q s ω (n + 1) = run Q (exec ω ins s) ω n :=
  run_exec hh (by rw [hpc]; exact hE i ins hB)

end DetANN.HPIM.PP

namespace DetANN.HPIM.PP

open PNormReg PNormRegLib DetANN.HPIM.QP

end DetANN.HPIM.PP

-- ===== PP_Prog =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth

/-- The child blocks and their lengths. -/
structure Blocks where
  med : ℕ → Program
  comps : ℕ → Program
  build : ℕ → Program
  bal : ℕ → Program
  Lm : ℕ
  Lc : ℕ
  Lb : ℕ
  Lbal : ℕ

namespace Blocks

/-- Offset of piece 1. -/
def o1 (B : Blocks) : ℕ := 39

/-- Offset of piece 2. -/
def o2 (B : Blocks) : ℕ := 39 + 14

end Blocks

end DetANN.HPIM.PP

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  rw [run_add, run_succ, run_zero]

/-- `cellsWritten` over consecutive run segments. -/
lemma cellsWritten_add (P : Program) (s : State) (a b : ℕ) :
    cellsWritten P s (a + b) = cellsWritten P s a ∪ cellsWritten P (run P s detTape a) b := by
  ext c
  simp only [cellsWritten, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hc⟩
    by_cases hia : i < a
    · exact Or.inl ⟨i, hia, hc⟩
    · refine Or.inr ⟨i - a, by omega, ?_⟩
      rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hc
  · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
    · exact ⟨i, by omega, hc⟩
    · exact ⟨a + i, by omega, by rw [run_add]; exact hc⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

variable (B : Blocks)

end DetANN.HPIM.PP

-- ===== PP_Det =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- One admissible deterministic instruction. -/
def Good (op : Instr) : Prop :=
  (match op with
    | .core (.const _ value) => ∃ q : ℚ, value = (q : ℝ)
    | .core .accept | .core .reject => False
    | _ => True) ∧ (∀ r, op ≠ .coin r) ∧ (∀ r a e, op ≠ .rpow r a e)

end DetANN.HPIM.PP

-- ===== PP_Step =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN DetANN.HPIM

/-- The cell stored to by instruction `ins` in state `s`. -/
def wcell (ins : Instr) (s : State) : Option (Bool × ℤ) :=
  match ins with
  | .core (.store q _) => some (true, s.core.ptrs q)
  | .integerStore a _ => some (false, s.core.ptrs a)
  | _ => none

lemma cw_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i) (hB : B[i]? = some ins) :
    cellsWritten Q s (n + 1) = (wcell ins s).toFinset ∪ cellsWritten Q (exec detTape ins s) n := by
  have hQ : Q[s.core.pc]? = some ins := by rw [hpc]; exact hE i ins hB
  rw [show n + 1 = 1 + n by omega, cellsWritten_add]
  congr 1
  · simp only [cellsWritten, Finset.range_one, Finset.singleton_biUnion, run_zero, writtenCell, hh,
      Bool.false_eq_true, if_false, hQ]
    cases ins with
    | core i => cases i <;> rfl
    | _ => rfl
  · rw [run_succ, run_zero, DetANN.HPIM.QP.step_eq_exec Q detTape s ins hh hQ]

lemma cw_zero (Q : Program) (s : State) : cellsWritten Q s 0 = ∅ := cellsWritten_zero Q s

end DetANN.HPIM.PP

-- ===== BB_Lay =====
namespace DetANN.HPIM.BB

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.PP DetANN.HPIM.QP

variable {m : ℕ}

/-- The output tree `B` is stored at `u` with all its cells in `[u, u')` (integer) and `[v, v')`
(real), stably under any change outside these ranges. -/
def Good (s : State) (u v u' v' : ℤ) (B : BoxTree m) : Prop :=
  ∀ s'' : State, (∀ z, u ≤ z → z < u' → s''.integerMemory z = s.integerMemory z) →
    (∀ z, v ≤ z → z < v' → s''.core.mem z = s.core.mem z) → BoxTreeAt m s'' u B

lemma good_mono {s s2 : State} {u v u' v' : ℤ} {B : BoxTree m} (h : Good s u v u' v' B)
    (hI : ∀ z, u ≤ z → z < u' → s2.integerMemory z = s.integerMemory z)
    (hM : ∀ z, v ≤ z → z < v' → s2.core.mem z = s.core.mem z) : Good s2 u v u' v' B :=
  fun s'' h1 h2 => h s'' (fun z a b => (h1 z a b).trans (hI z a b)) (fun z a b => (h2 z a b).trans (hM z a b))

end DetANN.HPIM.BB

-- ===== SegStep =====
namespace DetANN.HPIM.SegStep

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.PP

lemma embeds_app_right {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) :
    Embeds Q B (o + A.length) := by
  intro i x hx
  have := h (A.length + i) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx)
  rwa [← Nat.add_assoc] at this

lemma embeds_app_left {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) : Embeds Q A o := by
  intro i x hx
  exact h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx)

end DetANN.HPIM.SegStep

-- ===== T32_EvProg =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

lemma len_evA (off : ℕ) : (evA off).length = 43 := rfl

lemma len_fw (off : ℕ) : (fw off).length = 23 := rfl

lemma len_evB (off : ℕ) : (evB off).length = 14 := rfl

lemma ev_len (off : ℕ) : (ev off).length = 80 := by
  simp only [ev, List.length_append, len_evA, len_fw, len_evB]

end DetANN.Supplement.Thm32

-- ===== T11_Emb =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN.Supplement.Thm32 DetANN.HPIM.SegStep

lemma emb_of_eq {Q B : Program} (h : Q = B) : Embeds Q B 0 := fun i x hx => by subst h; simpa using hx

lemma emb_trans {Q M B : Program} {o : ℕ} (h1 : Embeds Q M 0) (h2 : Embeds M B o) : Embeds Q B o :=
  fun i x hx => by simpa using h1 (o + i) x (h2 i x hx)

lemma len_reloc (p : RelocParams) (P : Program) : (reloc p P).length = 2 * P.length := by
  unfold reloc
  induction P with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; ring

lemma len_pre (q : ℚ) : (pre q 0).length = 407 := by
  have a : (preA q 0).length = 41 := rfl
  have b0 : (preB0 q 0).length = 51 := rfl
  have b1 : (preB1 q 0).length = 73 := rfl
  have b2 : (preB2 q 0).length = 53 := rfl
  have b3 : (preB3 q 0).length = 41 := rfl
  have b4 : (preB4 q 0).length = 48 := rfl
  have b5 : (preB5 q 0).length = 67 := rfl
  have b6 : (preB6 q 0).length = 10 := rfl
  simp only [pre, List.length_append, a, b0, b1, b2, b3, b4, b5, b6, len_fw]

lemma len_reloc_pre {p : RelocParams} {q : ℚ} : (reloc p (pre q 0)).length = 814 := by
  rw [len_reloc, len_pre]

lemma len_reloc_ev {p : RelocParams} : (reloc p (ev 0)).length = 160 := by
  rw [len_reloc, ev_len]

lemma len_zeroRegs (r q a b : ℕ) : (zeroRegs r q a b).length = a + b := by
  simp [zeroRegs]

lemma len_opre0 (c0 Cb K Cp X3 : ℕ) : (opre0 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre1 (c0 Cb K Cp X3 : ℕ) : (opre1 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre2 (c0 Cb K Cp X3 : ℕ) : (opre2 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre3 (c0 Cb K Cp X3 : ℕ) : (opre3 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre4 (c0 Cb K Cp X3 : ℕ) : (opre4 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre5 (c0 Cb K Cp X3 : ℕ) : (opre5 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre6 (c0 Cb K Cp X3 : ℕ) : (opre6 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre7 (c0 Cb K Cp X3 : ℕ) : (opre7 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre8 (c0 Cb K Cp X3 : ℕ) : (opre8 c0 Cb K Cp X3).length = 5 := rfl

lemma len_opre9 (c0 Cb K Cp X3 : ℕ) : (opre9 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre10 (c0 Cb K Cp X3 : ℕ) : (opre10 c0 Cb K Cp X3).length = 31 := rfl

lemma len_opre11 (c0 Cb K Cp X3 : ℕ) : (opre11 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre12 (c0 Cb K Cp X3 : ℕ) : (opre12 c0 Cb K Cp X3).length = 2 := rfl

lemma emb_opre11 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre11 c0 Cb K Cp X3) 1550 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (h))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre10, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_ev, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre12 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre12 c0 Cb K Cp X3) 1610 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (h)
  simpa only [List.length_append, len_opre0, len_opre1, len_opre10, len_opre11, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_ev, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

lemma len_outerPreMain (c0 Cb K Cp X3 : ℕ) : (outerPreMain c0 Cb K Cp X3).length = 1612 := by
  simp only [outerPreMain, List.length_append, len_opre0, len_opre1, len_opre10, len_opre11, len_opre12, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_ev, len_reloc_pre]

lemma emb_preMain (Pre₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPre Pre₃ n3 c0 Cb K Cp X3) (outerPreMain c0 Cb K Cp X3) 0 :=
  embeds_app_left (emb_of_eq rfl)

lemma emb_preZero (Pre₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPre Pre₃ n3 c0 Cb K Cp X3) (zeroRegs 300 300 n3 n3) 1612 := by
  have h := embeds_app_left (embeds_app_right (emb_of_eq (rfl : outerPre Pre₃ n3 c0 Cb K Cp X3 = _)))
  simpa only [len_outerPreMain, Nat.zero_add] using h

lemma emb_preInner (Pre₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPre Pre₃ n3 c0 Cb K Cp X3)
      (reloc ⟨1612 + 2 * n3, 300, 300, 59, 62, 1582⟩ Pre₃) (1612 + 2 * n3) := by
  have h := embeds_app_right (embeds_app_right (emb_of_eq (rfl : outerPre Pre₃ n3 c0 Cb K Cp X3 = _)))
  simpa only [len_outerPreMain, len_zeroRegs, Nat.zero_add, two_mul] using h

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- The generic counted loop at head `H`: `n - t` rounds of at most `B` steps each. -/
lemma loop11 {Q : Program} {H : ℕ} (Inv : ℕ → State → Prop) (n B : ℕ)
    (hstep : ∀ t s, t < n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv (t + 1) (run Q s detTape u)) :
    ∀ k t s, t + k = n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ k * B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv n (run Q s detTape u) := by
  intro k
  induction k with
  | zero =>
    intro t s h hI hpc hh
    have : t = n := by omega
    subst this
    exact ⟨0, by simp, by rw [run_zero]; exact hpc, by rw [run_zero]; exact hh, by rw [run_zero]; rfl,
      by rw [run_zero]; exact hI⟩
  | succ k ih =>
    intro t s h hI hpc hh
    obtain ⟨u, hu, a1, a2, a3, a4⟩ := hstep t s (by omega) hI hpc hh
    obtain ⟨u', hu', b1, b2, b3, b4⟩ := ih (t + 1) _ (by omega) a4 a1 a2
    refine ⟨u + u', by rw [Nat.succ_mul]; omega, ?_⟩
    rw [run_add]
    exact ⟨b1, b2, by rw [b3, a3]; ring, b4⟩

/-- Every step writes at most one cell. -/
lemma cw_card_le (P : Program) (s : State) (t : ℕ) : (cellsWritten P s t).card ≤ t := by
  unfold cellsWritten
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ i ∈ Finset.range t, (writtenCell P (run P s detTape i)).toFinset.card
      ≤ ∑ _i ∈ Finset.range t, 1 := Finset.sum_le_sum fun i _ => by
        cases writtenCell P (run P s detTape i) <;> simp
    _ = t := by simp

end DetANN.Thm11

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma flat_getD' (m : ℕ) : ∀ (N : ℕ) (Y : Fin N → Fin m → ℝ) (g : ℕ) (hg : g < N) (j : ℕ) (hj : j < m),
    (List.ofFn fun i => List.ofFn (Y i)).flatten.getD (g * m + j) 0 = Y ⟨g, hg⟩ ⟨j, hj⟩ := by
  intro N
  induction N with
  | zero => intro Y g hg; omega
  | succ N ih =>
    intro Y g hg j hj
    rw [List.ofFn_succ, List.flatten_cons]
    rcases g with _ | g
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_ofFn]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      simp only [List.length_ofFn]
      have := ih (fun i => Y i.succ) g (by omega) j hj
      rw [show (g + 1) * m + j - m = g * m + j by rw [Nat.add_mul]; omega, this]
      rfl

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_im0 : (inputState Y δ).integerMemory 0 = N := by
  simp [inputState, PNormReg.initState]

lemma inp_im1 : (inputState Y δ).integerMemory 1 = m := by
  simp [inputState, PNormReg.initState]

lemma inp_pts (g : Fin N) (j : Fin m) :
    (inputState Y δ).core.mem (1 + (g : ℤ) * m + j) = Y g j := by
  have hz : (1 + (g : ℤ) * m + j) = ((g * m + j + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [inputState, PNormReg.initState]
  rw [if_pos (by positivity), hz, Int.toNat_natCast, List.getD_cons_succ]
  exact flat_getD' m N (fun i j => Y i j) g g.isLt j j.isLt

lemma inp_work : (inputState Y δ).work = 0 := rfl

end Input

end DetANN.Supplement.Thm32

-- ===== T32_Final =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.Supplement

section PreDet

variable (q : ℚ) (off : ℕ)

end PreDet

lemma log_two_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma p0_le {N d n : ℕ} (hn : 1 ≤ n) (hN : N ≤ n * n) (hd : d ≤ n) :
    (momentOrder N d : ℝ) ≤ 3 * (1 + Real.log n) := by
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  unfold momentOrder
  by_cases h0 : 8 * (N : ℝ) * d ≤ 1
  · have : Real.logb 4 (8 * N * d) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by positivity) h0
    rw [Nat.ceil_eq_zero.2 this]; push_cast; linarith
  · push Not at h0
    have hpos : 0 < 8 * (N : ℝ) * d := by linarith
    have hl0 : 0 ≤ Real.logb 4 (8 * N * d) := Real.logb_nonneg (by norm_num) h0.le
    have hc := Nat.ceil_lt_add_one hl0
    have hNn : (N : ℝ) ≤ n * n := by exact_mod_cast hN
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast hd
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb : 8 * (N : ℝ) * d ≤ 8 * (n : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ N := by positivity
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    have hlb : Real.logb 4 (8 * N * d) ≤ Real.logb 4 (8 * (n : ℝ) ^ 3) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hb
    have hl2 := log_two_half
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hv : Real.logb 4 (8 * (n : ℝ) ^ 3) ≤ 3 / 2 + 3 * Real.log n := by
      rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow, e8, e4,
        div_le_iff₀ (by linarith)]
      push_cast
      nlinarith
    linarith

end DetANN.Supplement.Thm32

-- ===== T11_PairFrame =====
namespace DetANN.Thm11

open PNormReg PNormRegLib SmaleNinth

lemma pair_frame (p : RelocParams) (ω : ℕ → Bool) (nR nQ : ℕ) (ins : Instr) (hok : InstrOK nR nQ ins)
    (r : State) :
    (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.ptrs x = r.core.ptrs x) ∧
    (∀ x, (∀ i < nR, x ≠ p.roff + i) →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.regs x = r.core.regs x) := by
  constructor
  · intro x hx ht
    have hx' : ∀ q, q < nQ → (x = p.qoff + q) = False := fun q hq => eq_false (hx q hq)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht]
  · intro x hx
    have hx' : ∀ i, i < nR → (x = p.roff + i) = False := fun i hi => eq_false (hx i hi)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx'] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx']

end DetANN.Thm11

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma stepE {P : Program} {ω : ℕ → Bool} {s : State} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s :=
  step_eq_exec P ω s ins hh h

lemma bounded_step {P : Program} {ω : ℕ → Bool} {X : ℤ} {s : State} (hs : PBounded X s)
    (hlit : LitBound P X) (hX : 1 ≤ X) : PBounded (2 * X) (step P ω s) := by
  have := bounded_run P ω X s hs hlit hX 1
  rwa [pow_one, mul_comm] at this

lemma LitBound.mono' {P : Program} {L L' : ℤ} (h : LitBound P L) (hL : L ≤ L') : LitBound P L' :=
  fun q c hc => (h q c hc).trans hL

/-- At a missing or `accept`/`reject` instruction the machine is stuck: only `work` changes. -/
def Stuck (P : Program) (pc : ℕ) : Prop :=
  P[pc]? = none ∨ P[pc]? = some (.core .accept) ∨ P[pc]? = some (.core .reject)

lemma run_stuck {P : Program} {ω : ℕ → Bool} {s : State} (hh : s.halted = false)
    (hs : Stuck P s.core.pc) : ∀ t, (run P s ω t).halted = false ∧ (run P s ω t).core.pc = s.core.pc
  | 0 => ⟨hh, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := run_stuck (ω := ω) hh hs t
    have key : ∀ u : State, u.halted = false → u.core.pc = s.core.pc →
        (step P ω u).halted = false ∧ (step P ω u).core.pc = s.core.pc := by
      intro u hu hp
      rcases hs with h | h | h
      · rw [← hp] at h; simp [step, hu, h]; exact hp
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
    have : run P s ω (t + 1) = step P ω (run P s ω t) := by
      simp only [run, Function.iterate_succ_apply']
    rw [this]
    exact key _ h1 h2

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

/-- A halted state stutters forever. -/
lemma run_of_halted {P : Program} {ω : ℕ → Bool} {s : State} (h : s.halted = true) :
    ∀ t, run P s ω t = s
  | 0 => rfl
  | t + 1 => by rw [run_succ, show step P ω s = s by simp [step, h]]; exact run_of_halted h t

lemma getElem?_pairs {α β : Type*} (f g : α → β) :
    ∀ (L : List α) (i : ℕ), (L.flatMap fun x => [f x, g x])[2 * i]? = L[i]?.map f ∧
      (L.flatMap fun x => [f x, g x])[2 * i + 1]? = L[i]?.map g
  | [], i => by simp
  | a :: L, 0 => by simp
  | a :: L, i + 1 => by
    obtain ⟨h1, h2⟩ := getElem?_pairs f g L i
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl,
      List.getElem?_cons_succ, List.length_cons]
    exact ⟨h1, h2⟩

lemma reloc_fetch {p : RelocParams} {P Q : Program} {pc : ℕ} {ins : Instr}
    (hE : Embeds Q (reloc p P) p.cOff) (h : P[pc]? = some ins) :
    Q[p.cOff + 2 * pc]? = some (p.pair ins).1 ∧ Q[p.cOff + 2 * pc + 1]? = some (p.pair ins).2 := by
  obtain ⟨h1, h2⟩ := getElem?_pairs (fun ins => (p.pair ins).1) (fun ins => (p.pair ins).2) P pc
  rw [h] at h1 h2
  exact ⟨hE _ _ h1, by rw [add_assoc]; exact hE _ _ h2⟩

/-- The preparation instruction only advances the program counter (and may set `tmp`). -/
lemma prep_exec (p : RelocParams) (ω : ℕ → Bool) (ins : Instr) (r : State) :
    (exec ω (p.pair ins).1 r).halted = r.halted ∧
      (exec ω (p.pair ins).1 r).core.pc = r.core.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp [RelocParams.pair, RelocParams.noop, exec, coreExec]
  | _ => simp [RelocParams.pair, RelocParams.noop, exec, coreExec]

lemma cellsWritten_succ (P : Program) (s : State) (t : ℕ) :
    cellsWritten P s (t + 1) =
      (writtenCell P s).toFinset ∪ cellsWritten P (step P detTape s) t := by
  ext x
  simp only [cellsWritten, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    cases i with
    | zero => exact Or.inl hx
    | succ j => exact Or.inr ⟨j, by omega, by rwa [run_succ] at hx⟩
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact ⟨0, by omega, hx⟩
    · exact ⟨j + 1, by omega, by rwa [run_succ]⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

lemma cellsWritten_halted {P : Program} {s : State} (h : s.halted = true) (t : ℕ) :
    cellsWritten P s t = ∅ := by
  ext x; simp [cellsWritten, run_of_halted h, writtenCell, h]

/-- The two real steps of one relocated instruction write exactly the shifted virtual cell. -/
lemma cells_pair {p : RelocParams} {F : Frame} {P Q : Program} {ins : Instr} {r v : State}
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hok : InstrOK F.nR F.nQ ins)
    (hA : Agree p F r v) (hrh : r.halted = false) (hvh : v.halted = false)
    (hpc : r.core.pc = p.cOff + 2 * v.core.pc) (hins : P[v.core.pc]? = some ins) :
    (writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset =
      (writtenCell P v).toFinset.image (fun c => (c.1, F.b + c.2)) := by
  obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
  obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
  rw [stepE hrh (by rw [hpc]; exact hf1)]
  have e1 : writtenCell Q r = writtenCell [(p.pair ins).1] { r with core := { r.core with pc := 0 } } := by
    simp [writtenCell, hrh, hpc, hf1]
  have e2 : writtenCell Q (exec detTape (p.pair ins).1 r) =
      writtenCell [(p.pair ins).2]
        { exec detTape (p.pair ins).1 r with core := { (exec detTape (p.pair ins).1 r).core with pc := 0 } } := by
    simp [writtenCell, hp1, hrh, hp2, hpc, hf2]
  have e3 : writtenCell P v = writtenCell [ins] { v with core := { v.core with pc := 0 } } := by
    simp [writtenCell, hvh, hins]
  rw [e1, e2, e3]
  obtain ⟨⟨rpc, rr, rp, rm⟩, ri, rc, rh, rw⟩ := r
  obtain ⟨⟨vpc, vr, vp, vm⟩, vi, vc, vh, vw⟩ := v
  obtain ⟨hR, hQ, hB0, -, -, -, -, -, -⟩ := hA
  obtain ⟨hbt, hqv⟩ := hV
  simp only at hR hQ hB0 hrh hvh
  subst hrh hvh
  cases ins with
  | core i =>
    cases i with
    | store q i =>
      simp only [InstrOK] at hok
      simp [writtenCell, RelocParams.pair, exec, hQ q hok.1, hB0, add_comm F.b]
    | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]
  | integerStore a b =>
    simp only [InstrOK] at hok
    simp [writtenCell, RelocParams.pair, exec, hQ a hok.1, hB0, add_comm F.b]
  | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]

end T11RelocFAux

open T11RelocFAux DetANN.Thm11 in
/-- `reloc_sim_cells`, plus: the relocated run changes no pointer outside the renamed range and `tmp`, and
no real register outside the renamed range. -/
theorem DetANN.Thm11.reloc_sim_cellsF (p : RelocParams) (F : Frame) (P Q : Program) (X : ℤ)
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hU : UsesBelow P F.nR F.nQ)
    (hlit : LitBound P X) (hX : 1 ≤ X) (t : ℕ) (Y : ℤ) (r v : State) (hS : Sim p F r v)
    (hB : PBounded Y v) (hXY : X ≤ Y) (hR : Y * 2 ^ t ≤ F.R)
    (hh : (run P v detTape t).halted = true) :
    ∃ t', Agree p F (run Q r detTape t') (run P v detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P v t).image (fun c => (c.1, F.b + c.2)) ∧
      (∀ x, (∀ q < F.nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < F.nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have htape : (fun i => detTape (i + F.k)) = detTape := rfl
  induction t generalizing Y r v with
  | zero =>
    simp [run, hS.2.2.1] at hh
  | succ t ih =>
    obtain ⟨hA, hrh, hvh, hpc⟩ := hS
    have hY1 : (1 : ℤ) ≤ Y := hX.trans hXY
    have hYR : Y ≤ F.R := by
      have : Y ≤ Y * 2 ^ (t + 1) := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
      linarith
    have hlive : ¬ Stuck P v.core.pc := by
      intro hst
      have := (run_stuck (ω := detTape) hvh hst (t + 1)).1
      rw [hh] at this; exact Bool.noConfusion this
    obtain ⟨ins, hins⟩ : ∃ ins, P[v.core.pc]? = some ins := by
      cases h : P[v.core.pc]? with
      | none => exact absurd (Or.inl h) hlive
      | some ins => exact ⟨ins, rfl⟩
    have hna : ins ≠ .core .accept := fun e => hlive (Or.inr (Or.inl (e ▸ hins)))
    have hnr : ins ≠ .core .reject := fun e => hlive (Or.inr (Or.inr (e ▸ hins)))
    have hok := hU ins (List.mem_of_getElem? hins)
    obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
    obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
    have hr2 : run Q r detTape 2 = exec detTape (p.pair ins).2 (exec detTape (p.pair ins).1 r) := by
      show step Q detTape (step Q detTape r) = _
      rw [stepE hrh (by rw [hpc]; exact hf1)]
      exact stepE (by rw [hp1, hrh]) (by rw [hp2, hpc]; exact hf2)
    have hv1 : step P detTape v = exec detTape ins v := stepE hvh hins
    have hcells := cells_pair hE hV hok hA hrh hvh hpc hins
    -- real cells over `t' + 2` steps: the pair, then the rest
    have hsplit : ∀ t', cellsWritten Q r (t' + 2) =
        ((writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset) ∪
          cellsWritten Q (run Q r detTape 2) t' := by
      intro t'
      rw [show t' + 2 = (t' + 1) + 1 from rfl, cellsWritten_succ, cellsWritten_succ,
        Finset.union_assoc]
      rfl
    rw [cellsWritten_succ, hv1, Finset.image_union, ← hcells]
    rw [run_succ, hv1] at hh ⊢
    by_cases hhalt : ins = .halt
    · subst hhalt
      obtain ⟨hA', hpc', hrh', hvh'⟩ := sim_halt p F detTape r v hA
      rw [htape] at hA' hvh'
      refine ⟨2, ?_⟩
      rw [hr2, run_of_halted hvh', cellsWritten_halted hvh']
      refine ⟨hA', hpc', hrh'.trans hrh, ?_, (pair_frame p detTape F.nR F.nQ _ hok r).1,
        (pair_frame p detTape F.nR F.nQ _ hok r).2⟩
      rw [Finset.image_empty, Finset.union_empty]
      simpa [cellsWritten_zero] using hsplit 0
    · obtain ⟨hA', hpc', hrh', hvh'⟩ :=
        sim_exec p F detTape ins Y r v hV hok hA hpc hB hYR ⟨hna, hnr, hhalt⟩
      rw [htape] at hA' hpc' hvh'
      have hB' : PBounded (2 * Y) (exec detTape ins v) := by
        rw [← hv1]; exact bounded_step hB (LitBound.mono' hlit hXY) hY1
      obtain ⟨t', ht'A, ht'pc, ht'h, ht'c, ht'P, ht'R⟩ := ih (2 * Y) _ _
        ⟨hA', hrh'.trans hrh, hvh'.trans hvh, hpc'⟩ hB' (by linarith)
        (by rw [pow_succ] at hR; linarith) hh
      refine ⟨t' + 2, ?_⟩
      rw [run_add, hsplit, hr2, ht'c]
      exact ⟨ht'A, ht'pc, ht'h, rfl, fun x hx ht => by
        rw [ht'P x hx ht]; exact (pair_frame p detTape F.nR F.nQ _ hok r).1 x hx ht, fun x hx => by
        rw [ht'R x hx]; exact (pair_frame p detTape F.nR F.nQ _ hok r).2 x hx⟩

-- ===== T11_PreR =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_im_out (z : ℤ) (h0 : z ≠ 0) (h1 : z ≠ 1) : (inputState Y δ).integerMemory z = 0 := by
  simp only [inputState, PNormReg.initState]
  split_ifs with hz
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 2 : ℕ) : ℤ) := ⟨(z - 2).toNat, by omega⟩
    rw [Int.toNat_natCast]; simp
  · rfl

lemma inp_bounded (X : ℤ) (hN : (N : ℤ) ≤ X) (hm : (m : ℤ) ≤ X) : PBounded X (inputState Y δ) := by
  have h0 : (0 : ℤ) ≤ X := le_trans (by positivity) hN
  refine ⟨fun q => by simp [inputState, PNormReg.initState, h0], fun z => ?_⟩
  by_cases e0 : z = 0
  · subst e0; rw [inp_im0]; simpa using hN
  by_cases e1 : z = 1
  · subst e1; rw [inp_im1]; simpa using hm
  rw [inp_im_out Y δ z e0 e1]; simpa using h0

end Input

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Reloc =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

/-- The frame of a relocated run started from `r` with base `b` and radius `R`. -/
def virtFrame (nR nQ : ℕ) (b R : ℤ) (r : State) : Frame :=
  ⟨nR, nQ, b, R, r.cursor, r.work, r.core.mem, r.integerMemory⟩

end DetANN.Thm11

-- ===== T11_Lit =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma litBound_app {A B : Program} {X : ℤ} (hA : LitBound A X) (hB : LitBound B X) : LitBound (A ++ B) X :=
  fun q c h => (List.mem_append.1 h).elim (hA q c) (hB q c)

lemma lit_fw (off : ℕ) : LitBound (fw off) 2 := by
  intro a c hop; unfold fw at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_evA (off : ℕ) : LitBound (evA off) 2 := by
  intro a c hop; unfold evA at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_evB (off : ℕ) : LitBound (evB off) 2 := by
  intro a c hop; unfold evB at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_ev (off : ℕ) : LitBound (ev off) 2 := by
  unfold ev; exact litBound_app (litBound_app (lit_evA off) (lit_fw _)) (lit_evB off)

end DetANN.Thm11

-- ===== T11_Work =====
namespace DetANN.Thm11

open PNormReg

lemma step_work (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = false) :
    (step P ω s).work = s.work + 1 := by
  unfold step
  rw [if_neg (by simp [h])]
  split <;> rfl

lemma step_halted_of (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = true) : step P ω s = s := by
  unfold step; rw [if_pos h]

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  simp only [run, Function.iterate_succ_apply']

lemma run_work (P : Program) (s : State) (ω : ℕ → Bool) :
    ∀ t, (run P s ω t).halted = false → (run P s ω t).work = s.work + t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [run_succ'] at h ⊢
    have ht : (run P s ω t).halted = false := by
      cases e : (run P s ω t).halted
      · rfl
      · rw [step_halted_of P ω _ e, e] at h; exact absurd h (by decide)
    rw [step_work P ω _ ht, ih ht]; ring

end DetANN.Thm11

-- ===== T11_PreC =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

lemma padZ_apply (k d : ℕ) (x : ℕ → ℝ) (r : Fin (2 ^ k)) : padZ k d x r = if (r : ℕ) < d then x r else 0 := rfl

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreB =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma le_clogR (B : ℝ) : B ≤ (2 ^ clogR B : ℕ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈B⌉₊
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Radius =====
namespace DetANN.Thm11

open DetANN

lemma sixteen_cube_le (n : ℕ) (hn : 1 ≤ n) : 16 * n ^ 3 ≤ 64 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 3 ≤ 8 * m ^ 3 := by
      have : m + 1 ≤ 2 * m := by omega
      calc (m + 1) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * m ^ 3 := by ring
    calc 16 * (m + 1) ^ 3 ≤ 16 * (8 * m ^ 3) := Nat.mul_le_mul_left 16 h1
      _ ≤ 64 * (16 * m ^ 3) := by nlinarith
      _ ≤ 64 * 64 ^ m := Nat.mul_le_mul_left 64 ih
      _ = 64 ^ (m + 1) := by ring

/-- **`p₀ ≤ 3n`** when `N ≤ n²` and `d' ≤ 2n`. -/
lemma p0_le_3n (N dp n : ℕ) (hn : 1 ≤ n) (hN : N ≤ n * n) (hd : dp ≤ 2 * n) : momentOrder N dp ≤ 3 * n := by
  unfold momentOrder
  apply Nat.ceil_le.2
  have h16 : 8 * N * dp ≤ 4 ^ (3 * n) := by
    have h1 : 8 * N * dp ≤ 16 * n ^ 3 :=
      calc 8 * N * dp ≤ 8 * (n * n) * (2 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hN) hd
        _ = 16 * n ^ 3 := by ring
    rw [pow_mul]; norm_num
    exact le_trans h1 (sixteen_cube_le n hn)
  rcases Nat.eq_zero_or_pos (8 * N * dp) with h0 | hpos
  · have : (8 : ℝ) * N * dp = 0 := by exact_mod_cast h0
    rw [this, Real.logb_zero]; positivity
  · have hposR : (0 : ℝ) < 8 * N * dp := by exact_mod_cast hpos
    rw [Real.logb_le_iff_le_rpow (by norm_num) hposR, Real.rpow_natCast]
    exact_mod_cast h16

end DetANN.Thm11

-- ===== T11_ABCAux =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

lemma Jw_eq (k : ℕ) (ε : ℝ) (v : Fin (2 ^ k)) (w : Fin (16 ^ walkLen ε)) :
    Jw k ε v w = (annTuples k ε v (finFunctionFinEquiv.symm w) : ℕ) := by
  unfold Jw; rw [dif_pos ⟨v.isLt, w.isLt⟩]

lemma innerPts_apply (n k d L W16 : ℕ) (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ)
    (x : ℕ → ℕ → ℝ) (v : ℕ) (i : Fin n) (c : Fin (W16 * L)) :
    innerPts n k d L W16 ξ J x v i c = sbN k L ξ (padZ k d (x i)) (J v ((c : ℕ) / L)) ((c : ℕ) % L) := rfl

end DetANN.Thm11

-- ===== T11_Links =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

variable {d n : ℕ}

/-- The constant `C₀ = 2^m τ²/p₀` of the run. -/
noncomputable def runC0 (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (m : ℕ) : ℝ :=
  (2 ^ m : ℝ) * annTau ε ^ 2 / (momentOrder (diffSet k P).card (2 ^ k) : ℝ)

lemma annReps_runC0 (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (hp : 0 < momentOrder (diffSet k P).card (2 ^ k)) : annReps (runC0 k P ε m) k P ε = 2 ^ m := by
  unfold annReps numReps runC0
  have hτ : 0 < annTau ε := by unfold annTau; positivity
  have hp' : (0 : ℝ) < (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by exact_mod_cast hp
  rw [show (2 ^ m : ℝ) * annTau ε ^ 2 / (momentOrder (diffSet k P).card (2 ^ k) : ℝ) * (annTau ε ^ 2)⁻¹ *
      (momentOrder (diffSet k P).card (2 ^ k) : ℝ) = ((2 ^ m : ℕ) : ℝ) by
    push_cast; field_simp]
  exact Nat.ceil_natCast _

lemma gSigns_cast (k : ℕ) (τ : ℝ) (p₀ : ℕ) (D : Finset (EuclideanSpace ℝ (Fin (2 ^ k)))) {L L' : ℕ}
    (h : L = L') (ℓ : Fin L) (r : Fin (2 ^ k)) : gSigns k τ p₀ D L ℓ r = gSigns k τ p₀ D L' (Fin.cast h ℓ) r := by
  subst h; rfl

lemma annSigns_eq (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    annSigns C₀ k P ε = gSigns k (annTau ε) (momentOrder (diffSet k P).card (2 ^ k)) (diffSet k P)
      (annReps C₀ k P ε) := rfl

end DetANN.Thm11

-- ===== T11_Math =====
namespace DetANN.Thm11

open Finset

lemma superProj_sub {d n : ℕ} (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin (2 ^ k)) (z₁ z₂ : EuclideanSpace ℝ (Fin (2 ^ k))) :
    superProj C₀ k P ε v (z₁ - z₂) = superProj C₀ k P ε v z₁ - superProj C₀ k P ε v z₂ := by
  ext c
  simp [superProj, map_sub]

lemma superProj_norm {d n : ℕ} (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin (2 ^ k)) (z : EuclideanSpace ℝ (Fin (2 ^ k))) :
    ‖superProj C₀ k P ε v z‖ ^ 2 = superNormSq (annBlocks C₀ k P ε) (annTuples k ε) v z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold superNormSq
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp finFunctionFinEquiv.symm
    (fun o => ∑ r, ((annBlocks C₀ k P ε (annTuples k ε v o)) z r) ^ 2)]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro r _
  unfold superProj
  rw [WithLp.ofLp_toLp, Equiv.symm_apply_apply]

lemma padVec_injective {d : ℕ} (m : ℕ) (hd : d ≤ m) :
    Function.Injective (padVec (d := d) m) := by
  intro x y h
  ext r
  have := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨r, by omega⟩) h
  simpa [padVec, r.isLt] using this

/-- The greedy blocks are balanced on the padded points. -/
lemma annBlocks_balanced :
    ∃ C₀s : ℝ, 0 < C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ → ∀ (d n k : ℕ), d ≤ 2 ^ k → 2 ≤ n →
      ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          IsBalancedBlockSystem (annTau ε) (paddedSet k P) (annBlocks C₀ k P ε) := by
  obtain ⟨C₀s, hC₀s, hG⟩ := theorem_3_2_greedy
  refine ⟨C₀s, hC₀s, fun C₀ hC₀ d n k hdk hn P hP ε hε hε1 => ?_⟩
  obtain ⟨hpm, hHH, -⟩ := sylvester_hadamard k
  have hτ : 0 < annTau ε := by unfold annTau; positivity
  have hτ1 : annTau ε < 1 := by
    unfold annTau
    have : ε ^ 2 < 1 := by nlinarith
    rw [div_lt_one (by norm_num)]; nlinarith
  have hpad := padVec_injective (d := d) (2 ^ k) hdk
  have hD0 : ∀ v ∈ diffSet k P, v ≠ 0 := by
    intro v hv
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    intro h0
    have := hP (hpad (sub_eq_zero.1 h0))
    exact absurd this (ne_of_lt hij)
  have hpair : ∀ x ∈ paddedSet k P, ∀ y ∈ paddedSet k P, x ≠ y → x - y ∈ diffSet k P ∨ y - x ∈ diffSet k P := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hij : i ≠ j := fun h => hxy (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨(i, j), by simp [h], rfl⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨(j, i), by simp [h], rfl⟩)
  have hcard : 1 ≤ (diffSet k P).card := by
    apply Finset.card_pos.2
    exact ⟨_, Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp, rfl⟩⟩
  have := hG C₀ hC₀ (2 ^ k) Nat.one_le_two_pow (sylvester k) hpm (by rw [hHH]) (annTau ε) hτ hτ1
    (paddedSet k P) (diffSet k P) hD0 hpair hcard
  exact this.2.2

/-- Balanced blocks make every projected database injective. -/
lemma projDB_injective {d n k : ℕ} (hdk : d ≤ 2 ^ k) (C₀ : ℝ) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (hP : Function.Injective P) (ε : ℝ) (hτ1 : annTau ε < 1)
    (hbal : IsBalancedBlockSystem (annTau ε) (paddedSet k P) (annBlocks C₀ k P ε)) (v : Fin (2 ^ k)) :
    Function.Injective (projDB C₀ k P ε v) := by
  intro i j hij
  set x := padVec (2 ^ k) (P i)
  set y := padVec (2 ^ k) (P j)
  have h0 : superNormSq (annBlocks C₀ k P ε) (annTuples k ε) v (x - y) = 0 := by
    rw [← superProj_norm, superProj_sub]
    have : superProj C₀ k P ε v x = superProj C₀ k P ε v y := hij
    rw [this, sub_self, norm_zero]; ring
  have hterm : ‖annBlocks C₀ k P ε (annTuples k ε v (fun _ => 0)) (x - y)‖ ^ 2 = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => by positivity)).1 h0
    exact hs (fun _ => 0) (Finset.mem_univ _)
  have hx : x ∈ paddedSet k P := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hy : y ∈ paddedSet k P := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hb := (hbal.2 x hx y hy (annTuples k ε v (fun _ => 0))).1
  rw [hterm] at hb
  have hc : 0 < (1 - annTau ε) / ((2 ^ k : ℕ) : ℝ) := by
    apply div_pos (by linarith); positivity
  have hn : ‖x - y‖ ^ 2 ≤ 0 := by
    by_contra hneg
    push_neg at hneg
    have : 0 < (1 - annTau ε) / ((2 ^ k : ℕ) : ℝ) * ‖x - y‖ ^ 2 := mul_pos hc hneg
    linarith
  have hxy : x = y := by
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  exact hP (padVec_injective (2 ^ k) hdk hxy)

lemma theta0_pos : 0 < theta0 := by unfold theta0; positivity

lemma theta0_lt_one : theta0 < 1 := by
  unfold theta0
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- `walkLen ε` is the least `ℓ` with `θ₀^ℓ ≤ ε/200`, which is what the outer program computes. -/
lemma walkLen_le_iff (ε : ℝ) (hε : 0 < ε) (ℓ : ℕ) : walkLen ε ≤ ℓ ↔ theta0 ^ ℓ ≤ ε / 200 := by
  have hθ := theta0_pos
  have hb : 1 < 1 / theta0 := by rw [lt_div_iff₀ hθ, one_mul]; exact theta0_lt_one
  unfold walkLen
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hb (by positivity), Real.rpow_natCast, one_div, inv_pow]
  rw [le_inv_comm₀ (by positivity) (by positivity), inv_div]

end DetANN.Thm11

-- ===== T11_PreLinks =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma run_zero' (P : Program) (s : State) (ω : ℕ → Bool) : run P s ω 0 = s := rfl

lemma run_stable (P : Program) (s : State) (ω : ℕ → Bool) (t₀ : ℕ) (h : (run P s ω t₀).halted = true) :
    ∀ t', t₀ ≤ t' → run P s ω t' = run P s ω t₀ := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => rfl
  | succ t' _ ih => rw [run_succ', ih, step_halted_of P ω _ h]

/-- **The minimal halting time.** -/
lemma halt_min (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) (hs : s.halted = false)
    (ht : (run P s ω t).halted = true) :
    ∃ t₀, t₀ ≤ t ∧ 1 ≤ t₀ ∧ (run P s ω t₀).halted = true ∧ (run P s ω t₀).work = s.work + t₀ ∧
      ∀ t', t₀ ≤ t' → run P s ω t' = run P s ω t₀ := by
  classical
  have hex : ∃ t, (run P s ω t).halted = true := ⟨t, ht⟩
  set t₀ := Nat.find hex with ht₀
  have h₀ : (run P s ω t₀).halted = true := Nat.find_spec hex
  have hle : t₀ ≤ t := Nat.find_min' hex ht
  have hpos : 1 ≤ t₀ := by
    by_contra hc
    have : t₀ = 0 := by omega
    rw [this, run_zero', hs] at h₀
    exact absurd h₀ (by decide)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₀ = t₁ + 1 := ⟨t₀ - 1, by omega⟩
  have hnot : (run P s ω t₁).halted = false := by
    have := Nat.find_min hex (show t₁ < t₀ by omega)
    simpa using this
  refine ⟨t₀, hle, hpos, h₀, ?_, run_stable P s ω t₀ h₀⟩
  rw [ht₁, run_succ', step_work P ω _ hnot, run_work P s ω t₁ hnot]
  ring

/-- **`InnerSpec` forces `C' ≥ 1`:** with `C' = 0` the preprocessing time bound is `0`, but a halting
run from an input layout takes at least one step. -/
lemma cp_pos {Pre₃ Qry₃ : Program} {C : ℝ} {K Cp : ℕ} (h : InnerSpec Pre₃ Qry₃ C K Cp) : 1 ≤ Cp := by
  by_contra hc
  have h0 : Cp = 0 := by omega
  obtain ⟨t, ht, hw, -⟩ := h 1 1 le_rfl le_rfl (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
    (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨t₀, ht₀, h1, -, hw0, hst⟩ := halt_min Pre₃ _ detTape t rfl ht
  rw [hst t ht₀, hw0, h0] at hw
  have : t₀ = 0 := by simpa [inp_work] using hw
  omega

lemma diffSet_card_pos {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 2 ≤ n) :
    1 ≤ (diffSet k P).card := by
  apply Finset.card_pos.2
  refine ⟨_, Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fin.mk_lt_mk.2 (by norm_num)

lemma momentOrder_pos (N dp : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ dp) : 0 < momentOrder N dp := by
  unfold momentOrder
  apply Nat.ceil_pos.2
  apply Real.logb_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ dp := by exact_mod_cast hd
  nlinarith

lemma p0_pos {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 2 ≤ n) :
    0 < momentOrder (diffSet k P).card (2 ^ k) :=
  momentOrder_pos _ _ (diffSet_card_pos k P hn) Nat.one_le_two_pow

lemma tauOf_eq (ε : ℝ) : tauOf ε = annTau ε := by unfold tauOf annTau; ring

lemma inputState_congr {N a b : ℕ} (h : a = b) (Y : Fin N → EuclideanSpace ℝ (Fin a))
    (Y' : Fin N → EuclideanSpace ℝ (Fin b)) (hY : ∀ i c, Y i c = Y' i (Fin.cast h c)) (θ : ℝ) :
    inputState Y θ = inputState Y' θ := by
  subst h
  have : Y = Y' := by
    funext i
    ext c
    exact hY i c
  rw [this]

lemma padZ_xin {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (i : Fin n) :
    padZ k d (xin P ε i) = padVec (2 ^ k) (P i) := by
  ext r
  rw [padZ_apply]
  simp only [padVec]
  by_cases hr : (r : ℕ) < d
  · rw [if_pos hr, dif_pos hr]
    unfold xin
    exact inp_pts P ε i ⟨r, hr⟩
  · rw [if_neg hr, dif_neg hr]

lemma inner_eq_aux {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (m R : ℕ)
    (hR : R = 2 ^ m) (p0 : ℕ) (D : Finset (EuclideanSpace ℝ (Fin (2 ^ k)))) (v : Fin (2 ^ k)) (θ : ℝ) :
    inputState (innerPts n k d (2 ^ m) (16 ^ walkLen ε) (gSigns k (annTau ε) p0 D (2 ^ m)) (Jw k ε)
        (xin P ε) v) θ =
      inputState (fun i : Fin n => (WithLp.toLp 2 fun c : Fin (16 ^ walkLen ε * R) =>
        signedBlocks (sylvester k) R (gSigns k (annTau ε) p0 D R)
          (annTuples k ε v (finFunctionFinEquiv.symm (finProdFinEquiv.symm c).1)) (padVec (2 ^ k) (P i))
          (finProdFinEquiv.symm c).2 : EuclideanSpace ℝ (Fin (16 ^ walkLen ε * R)))) θ := by
  subst hR
  apply inputState_congr rfl
  intro i c
  rw [innerPts_apply, padZ_xin]
  have hL : 0 < 2 ^ m := Nat.two_pow_pos m
  have hw : (c : ℕ) / 2 ^ m < 16 ^ walkLen ε := by
    rw [Nat.div_lt_iff_lt_mul hL]; exact c.isLt
  have hl : (c : ℕ) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hL
  have e1 : (finProdFinEquiv.symm c).1 = ⟨(c : ℕ) / 2 ^ m, hw⟩ := by
    ext; simp [finProdFinEquiv_symm_apply]
  have e2 : (finProdFinEquiv.symm c).2 = ⟨(c : ℕ) % 2 ^ m, hl⟩ := by
    ext; simp [finProdFinEquiv_symm_apply]
  have hJ := Jw_eq k ε v ⟨(c : ℕ) / 2 ^ m, hw⟩
  simp only at hJ
  rw [hJ]
  unfold sbN
  rw [dif_pos ⟨(annTuples k ε v _).isLt, hl⟩]
  simp only [Fin.cast_eq_self, e1, e2]

/-- **The inner databases.** The window `v` written by phase C is the input layout of
`projDB (runC0 k P ε m) k P ε v`. -/
lemma inner_eq {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (hp : 0 < momentOrder (diffSet k P).card (2 ^ k)) (v : Fin (2 ^ k)) (θ : ℝ) :
    inputState (innerPts n k d (2 ^ m) (16 ^ walkLen ε)
        (gSigns k (tauOf ε) (momentOrder (diffSet k P).card (2 ^ k)) (diffSet k P) (2 ^ m))
        (Jw k ε) (xin P ε) v) θ =
      inputState (projDB (runC0 k P ε m) k P ε v) θ := by
  rw [tauOf_eq]
  exact inner_eq_aux k P ε m _ (annReps_runC0 k P ε hε m hp) _ _ v θ

end DetANN.Thm11

-- ===== T11_PreInner =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

/-- The inner preprocessing time plus the inner query time is at most `xB`. -/
lemma inner_le_xB (C : ℝ) (K Cp Cb n M : ℕ) (δ : ℝ) (hC : 1 < C) (hCb : C ≤ Cb) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (t₀ q : ℝ)
    (ht : t₀ ≤ (Cp : ℝ) * ((n : ℝ) + M) ^ K * (C / δ) ^ ((K : ℝ) * M) * Real.log (n / δ) ^ K)
    (hq : q ≤ (Cp : ℝ) * (M : ℝ) ^ 2 * Real.log (n / δ) ^ 2) :
    t₀ + q ≤ xB Cb K Cp n M δ := by
  unfold xB
  simp only [Int.cast_natCast]
  set x := (n : ℝ) / δ with hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hδ]; linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlx : Real.log x ≤ x := Real.log_le_self (by linarith)
  have hCp0 : (0 : ℝ) ≤ Cp := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hnM : (0 : ℝ) ≤ (n : ℝ) + M := by positivity
  -- the first term
  have hr : (C / δ) ^ ((K : ℝ) * M) = (C / δ) ^ (K * M) := by
    rw [← Nat.cast_mul, Real.rpow_natCast]
  have hCd : C / δ ≤ (Cb : ℝ) / δ := div_le_div_of_nonneg_right hCb hδ.le
  have hCd0 : 0 ≤ C / δ := by have : (0 : ℝ) < C := by linarith
                              positivity
  have h1 : (C / δ) ^ (K * M) ≤ ((Cb : ℝ) / δ) ^ (M * K) := by
    rw [mul_comm K M]; exact pow_le_pow_left₀ hCd0 hCd _
  have h2 : ((n : ℝ) + M) ^ K * Real.log x ^ K ≤ (((n : ℝ) + M) * x) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlx hnM) _
  have hA : (Cp : ℝ) * ((n : ℝ) + M) ^ K * (C / δ) ^ ((K : ℝ) * M) * Real.log x ^ K ≤
      (Cp : ℝ) * ((((n : ℝ) + M) * x) ^ K * ((Cb : ℝ) / δ) ^ (M * K)) := by
    rw [hr]
    have e : (Cp : ℝ) * ((n : ℝ) + M) ^ K * (C / δ) ^ (K * M) * Real.log x ^ K =
        (Cp : ℝ) * ((((n : ℝ) + M) ^ K * Real.log x ^ K) * (C / δ) ^ (K * M)) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hCp0
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  -- the second term
  have hB : (Cp : ℝ) * (M : ℝ) ^ 2 * Real.log x ^ 2 ≤ (M : ℝ) * M * x * x * Cp := by
    have : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hl0 hlx 2
    have : (M : ℝ) ^ 2 * Real.log x ^ 2 ≤ (M : ℝ) ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  linarith

/-- **One inner run.** For each tuple `v` there is a halting time `t₀` of `Pre₃` on `projDB … v` such
that `t₀` plus any inner query time `t' ≤ innerQT` is at most `2^c`. -/
lemma inner_time {d n : ℕ} (Pre₃ Qry₃ : Program) (C : ℝ) (K Cp Cb : ℕ) (hC : 1 < C) (hCb : C ≤ Cb)
    (hIS : InnerSpec Pre₃ Qry₃ C K Cp) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (C₀ : ℝ) (L : ℕ) (hL : annReps C₀ k P ε = L) (hL1 : 1 ≤ L)
    (hinj : ∀ v, Function.Injective (projDB C₀ k P ε v)) (v : Fin (2 ^ k)) :
    ∃ t₀ : ℕ, (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape t₀).halted = true ∧
      ∀ t' : ℕ, (t' : ℝ) ≤ innerQT Cp C₀ k P ε →
        t₀ + t' ≤ 2 ^ cB Cb K Cp n (16 ^ walkLen ε * L) (ε * (1 / 100)) := by
  have hM1 : 1 ≤ 16 ^ walkLen ε * annReps C₀ k P ε := by
    rw [hL]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hδ : 0 < ε / 100 := by positivity
  have hδ1 : ε / 100 < 1 / 2 := by linarith
  obtain ⟨t, ht, hw, -, -⟩ := hIS _ n hM1 hn (projDB C₀ k P ε v) (hinj v) (ε / 100) hδ hδ1
  obtain ⟨t₀, ht₀, -, h₀, hw0, hst⟩ := halt_min Pre₃ _ detTape t rfl ht
  refine ⟨t₀, h₀, fun t' ht' => ?_⟩
  rw [hst t ht₀, hw0] at hw
  have hw' : ((t₀ : ℕ) : ℝ) ≤ (Cp : ℝ) * ((n : ℝ) + ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℝ)) ^ K *
      (C / (ε / 100)) ^ ((K : ℝ) * ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℝ)) *
      Real.log (n / (ε / 100)) ^ K := by
    have e : (inputState (projDB C₀ k P ε v) (ε / 100)).work = 0 := rfl
    rw [e, zero_add] at hw; exact hw
  have hq : ((t' : ℕ) : ℝ) ≤ (Cp : ℝ) * (((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℝ)) ^ 2 *
      Real.log (n / (ε / 100)) ^ 2 := ht'
  have h := inner_le_xB C K Cp Cb n (16 ^ walkLen ε * annReps C₀ k P ε) (ε / 100) hC hCb hn hδ hδ1 _ _ hw' hq
  rw [hL, show ε / 100 = ε * (1 / 100) by ring] at h
  have h2 := le_clogR (xB Cb K Cp n (16 ^ walkLen ε * L) (ε * (1 / 100)))
  have h3 : ((t₀ + t' : ℕ) : ℝ) ≤ ((2 ^ cB Cb K Cp n (16 ^ walkLen ε * L) (ε * (1 / 100)) : ℕ) : ℝ) := by
    push_cast; push_cast at h2; linarith
  exact_mod_cast h3

end DetANN.Thm11

-- ===== T11_PreAR =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

lemma two_pow_clog_le (d n : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) : 2 ^ Nat.clog 2 d ≤ 2 * n := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h
  · simp; omega
  · have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hk : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 d = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
    rw [hj] at this ⊢; rw [pow_succ]; simp only [Nat.pred_succ] at this; omega

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreSegD =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- Start the inner runs: `v := 0`, `b_v := b₀`. -/
lemma pid_init (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1578) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2) :
    (run Q s detTape 2).core.pc = 1580 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 23 = 0 ∧
      (run Q s detTape 2).core.ptrs 59 = s.core.ptrs 57 ∧
      (∀ x, x ≠ 23 → x ≠ 59 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 28) hS1550 rfl rfl rfl, cw_exec_at (i := 28) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS1550 rfl rfl rfl, cw_exec_at (i := 29) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Window `v`: enter the subroutine (zero the inner registers, run `Pre₃`). -/
lemma ip_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1580) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 23 < s.core.ptrs 5) :
    (run Q s detTape 2).core.pc = 1612 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 30) hS1550 rfl rfl rfl, cw_exec_at (i := 30) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS1550 rfl rfl rfl, cw_exec_at (i := 31) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

/-- Back from the subroutine: next window. -/
lemma ret3 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1582) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2) :
    (run Q s detTape 3).core.pc = 1580 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (run Q s detTape 3).core.ptrs 59 = s.core.ptrs 59 + s.core.ptrs 58 ∧
      (∀ x, x ≠ 23 → x ≠ 59 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 32) hS1550 rfl rfl rfl, cw_exec_at (i := 32) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS1550 rfl rfl rfl, cw_exec_at (i := 33) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS1550 rfl rfl rfl, cw_exec_at (i := 34) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Store the parameter cells `2 … 14`. -/
lemma ip_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1580) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 23) :
    (run Q s detTape 27).core.pc = 1611 ∧
      (run Q s detTape 27).halted = false ∧
      (run Q s detTape 27).core.ptrs 20 = 14 ∧
      (∀ x, x ≠ 20 → (run Q s detTape 27).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 27).core.regs = s.core.regs ∧
      (run Q s detTape 27).core.mem = s.core.mem ∧
      (run Q s detTape 27).integerMemory (2) = s.core.ptrs 3 ∧
      (run Q s detTape 27).integerMemory (3) = s.core.ptrs 4 ∧
      (run Q s detTape 27).integerMemory (4) = s.core.ptrs 5 ∧
      (run Q s detTape 27).integerMemory (5) = s.core.ptrs 51 ∧
      (run Q s detTape 27).integerMemory (6) = s.core.ptrs 52 ∧
      (run Q s detTape 27).integerMemory (7) = s.core.ptrs 8 ∧
      (run Q s detTape 27).integerMemory (8) = s.core.ptrs 7 ∧
      (run Q s detTape 27).integerMemory (9) = s.core.ptrs 46 ∧
      (run Q s detTape 27).integerMemory (10) = s.core.ptrs 57 ∧
      (run Q s detTape 27).integerMemory (11) = s.core.ptrs 58 ∧
      (run Q s detTape 27).integerMemory (12) = s.core.ptrs 36 ∧
      (run Q s detTape 27).integerMemory (13) = s.core.ptrs 40 ∧
      (run Q s detTape 27).integerMemory (14) = s.core.ptrs 15 ∧
      (∀ z, z ≠ 2 → z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 → z ≠ 7 → z ≠ 8 → z ≠ 9 → z ≠ 10 → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 14 → (run Q s detTape 27).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 27).work = s.work + 27 ∧
      ∀ c ∈ cellsWritten Q s 27, c = (false, 2) ∨ c = (false, 3) ∨ c = (false, 4) ∨ c = (false, 5) ∨ c = (false, 6) ∨ c = (false, 7) ∨ c = (false, 8) ∨ c = (false, 9) ∨ c = (false, 10) ∨ c = (false, 11) ∨ c = (false, 12) ∨ c = (false, 13) ∨ c = (false, 14) := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  have hS1610 := emb_trans hE (emb_opre12 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 30) hS1550 rfl rfl rfl, cw_exec_at (i := 30) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS1550 rfl rfl rfl, cw_exec_at (i := 35) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS1550 rfl rfl rfl, cw_exec_at (i := 36) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS1550 rfl rfl rfl, cw_exec_at (i := 37) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS1550 rfl rfl rfl, cw_exec_at (i := 38) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS1550 rfl rfl rfl, cw_exec_at (i := 39) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS1550 rfl rfl rfl, cw_exec_at (i := 40) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS1550 rfl rfl rfl, cw_exec_at (i := 41) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS1550 rfl rfl rfl, cw_exec_at (i := 42) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS1550 rfl rfl rfl, cw_exec_at (i := 43) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS1550 rfl rfl rfl, cw_exec_at (i := 44) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS1550 rfl rfl rfl, cw_exec_at (i := 45) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS1550 rfl rfl rfl, cw_exec_at (i := 46) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS1550 rfl rfl rfl, cw_exec_at (i := 47) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS1550 rfl rfl rfl, cw_exec_at (i := 48) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS1550 rfl rfl rfl, cw_exec_at (i := 49) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS1550 rfl rfl rfl, cw_exec_at (i := 50) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS1550 rfl rfl rfl, cw_exec_at (i := 51) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS1550 rfl rfl rfl, cw_exec_at (i := 52) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS1550 rfl rfl rfl, cw_exec_at (i := 53) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS1550 rfl rfl rfl, cw_exec_at (i := 54) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS1550 rfl rfl rfl, cw_exec_at (i := 55) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS1550 rfl rfl rfl, cw_exec_at (i := 56) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS1550 rfl rfl rfl, cw_exec_at (i := 57) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS1550 rfl rfl rfl, cw_exec_at (i := 58) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS1550 rfl rfl rfl, cw_exec_at (i := 59) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS1610 rfl rfl rfl, cw_exec_at (i := 0) hS1610 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _ _ _ _ _ _ _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp <;> omega)⟩

end DetANN.Thm11

-- ===== T11_Zero =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

lemma zeroRegs_get_const (roff qoff nR nQ j : ℕ) (hj : j < nR) :
    (zeroRegs roff qoff nR nQ)[j]? = some (Instr.core (.const (roff + j) (0 : ℝ))) := by
  unfold zeroRegs
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

lemma zeroRegs_get_pset (roff qoff nR nQ j : ℕ) (hj : j < nQ) :
    (zeroRegs roff qoff nR nQ)[nR + j]? = some (Instr.core (.pset (qoff + j) 0)) := by
  unfold zeroRegs
  rw [List.getElem?_append_right (by simp)]
  simp [hj]

/-- **The `zeroRegs` block**, embedded at `off`. -/
lemma zeroRegs_run (Q : Program) (roff qoff nR nQ off : ℕ) (hE : Embeds Q (zeroRegs roff qoff nR nQ) off)
    (s : State) (hpc : s.core.pc = off) (hh : s.halted = false) :
    (run Q s detTape (nR + nQ)).core.pc = off + nR + nQ ∧ (run Q s detTape (nR + nQ)).halted = false ∧
      (run Q s detTape (nR + nQ)).work = s.work + (nR + nQ) ∧
      (∀ i < nR, (run Q s detTape (nR + nQ)).core.regs (roff + i) = 0) ∧
      (∀ i < nQ, (run Q s detTape (nR + nQ)).core.ptrs (qoff + i) = 0) ∧
      (∀ x, (∀ i < nR, x ≠ roff + i) → (run Q s detTape (nR + nQ)).core.regs x = s.core.regs x) ∧
      (∀ x, (∀ i < nQ, x ≠ qoff + i) → (run Q s detTape (nR + nQ)).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape (nR + nQ)).core.mem = s.core.mem ∧
      (run Q s detTape (nR + nQ)).integerMemory = s.integerMemory := by
  -- the constants
  have A : ∀ j, j ≤ nR → (run Q s detTape j).core.pc = off + j ∧ (run Q s detTape j).halted = false ∧
      (run Q s detTape j).work = s.work + j ∧ (∀ i < j, (run Q s detTape j).core.regs (roff + i) = 0) ∧
      (∀ x, (∀ i < j, x ≠ roff + i) → (run Q s detTape j).core.regs x = s.core.regs x) ∧
      (run Q s detTape j).core.ptrs = s.core.ptrs ∧ (run Q s detTape j).core.mem = s.core.mem ∧
      (run Q s detTape j).integerMemory = s.integerMemory := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp [run, hpc], hh, by simp [run], fun i h => absurd h (by omega),
        fun x _ => rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (by omega)
      have hf : Q[(run Q s detTape j).core.pc]? = some (Instr.core (.const (roff + j) (0 : ℝ))) := by
        rw [a1]; exact hE j _ (zeroRegs_get_const roff qoff nR nQ j (by omega))
      rw [run_succ', step_eq_exec Q detTape _ _ a2 hf]
      refine ⟨by simp [exec, coreExec, a1]; ring, by simp [exec, a2], by simp [exec, a3]; ring,
        fun i hi => ?_, fun x hx => ?_, by simp [exec, coreExec, a6], by simp [exec, coreExec, a7],
        by simp [exec, a8]⟩
      · simp only [exec, coreExec, Function.update_apply]
        split_ifs with h
        · rfl
        · exact a4 i (by omega)
      · simp only [exec, coreExec, Function.update_apply]
        rw [if_neg (hx j (by omega))]
        exact a5 x (fun i hi => hx i (by omega))
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := A nR le_rfl
  -- the pointers
  have B : ∀ j, j ≤ nQ → (run Q s detTape (nR + j)).core.pc = off + nR + j ∧
      (run Q s detTape (nR + j)).halted = false ∧ (run Q s detTape (nR + j)).work = s.work + (nR + j) ∧
      (∀ i < nR, (run Q s detTape (nR + j)).core.regs (roff + i) = 0) ∧
      (∀ x, (∀ i < nR, x ≠ roff + i) → (run Q s detTape (nR + j)).core.regs x = s.core.regs x) ∧
      (∀ i < j, (run Q s detTape (nR + j)).core.ptrs (qoff + i) = 0) ∧
      (∀ x, (∀ i < j, x ≠ qoff + i) → (run Q s detTape (nR + j)).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape (nR + j)).core.mem = s.core.mem ∧
      (run Q s detTape (nR + j)).integerMemory = s.integerMemory := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simpa using b1, b2, by simpa using b3, b4, b5, fun i h => absurd h (by omega),
        fun x _ => by rw [add_zero, b6], b7, b8⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega)
      have hf : Q[(run Q s detTape (nR + j)).core.pc]? = some (Instr.core (.pset (qoff + j) 0)) := by
        rw [a1, add_assoc]; exact hE (nR + j) _ (zeroRegs_get_pset roff qoff nR nQ j (by omega))
      rw [show nR + (j + 1) = (nR + j) + 1 by ring, run_succ', step_eq_exec Q detTape _ _ a2 hf]
      refine ⟨by simp [exec, coreExec, a1]; ring, by simp [exec, a2], by simp [exec, a3]; ring,
        fun i hi => by simp [exec, coreExec, a4 i hi], fun x hx => by simp [exec, coreExec, a5 x hx],
        fun i hi => ?_, fun x hx => ?_, by simp [exec, coreExec, a8], by simp [exec, a9]⟩
      · simp only [exec, coreExec, Function.update_apply]
        split_ifs with h
        · rfl
        · exact a6 i (by omega)
      · simp only [exec, coreExec, Function.update_apply]
        rw [if_neg (hx j (by omega))]
        exact a7 x (fun i hi => hx i (by omega))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := B nQ le_rfl
  exact ⟨c1, c2, c3, c4, c6, c5, c7, c8, c9⟩

end DetANN.Thm11

-- ===== T11_PreD =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma step_work_le (P : Program) (ω : ℕ → Bool) (s : State) : (step P ω s).work ≤ s.work + 1 := by
  cases h : s.halted
  · rw [step_work P ω s h]
  · rw [step_halted_of P ω s h]; omega

lemma work_le (P : Program) (s : State) (ω : ℕ → Bool) : ∀ t, (run P s ω t).work ≤ s.work + t := by
  intro t
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run_succ']; have := step_work_le P ω (run P s ω t); omega

/-- **A relocated run from a given virtual state** that agrees with the window of `r`. -/
lemma reloc_from (p : RelocParams) (P Q : Program) (nR nQ : ℕ) (X Y R : ℤ) (t : ℕ) (r v : State)
    (hE : Embeds Q (reloc p P) p.cOff) (hb : p.base ≠ p.tmp)
    (hq : ∀ q < nQ, p.qoff + q ≠ p.base ∧ p.qoff + q ≠ p.tmp)
    (hU : UsesBelow P nR nQ) (hlit : LitBound P X) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hpc : r.core.pc = p.cOff) (hh : r.halted = false) (hvpc : v.core.pc = 0) (hvh : v.halted = false)
    (hvw : v.work = 0) (hvc : v.cursor = 0)
    (hreg : ∀ i < nR, r.core.regs (p.roff + i) = v.core.regs i)
    (hptr : ∀ q < nQ, r.core.ptrs (p.qoff + q) = v.core.ptrs q)
    (hmem : ∀ z, |z| ≤ R → r.core.mem (r.core.ptrs p.base + z) = v.core.mem z)
    (him : ∀ z, |z| ≤ R → r.integerMemory (r.core.ptrs p.base + z) = v.integerMemory z)
    (hB : PBounded Y v) (hR : Y * 2 ^ t ≤ R) (hht : (run P v detTape t).halted = true) :
    ∃ t', Agree p (virtFrame nR nQ (r.core.ptrs p.base) R r) (run Q r detTape t') (run P v detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P v t).image (fun c => (c.1, r.core.ptrs p.base + c.2)) ∧
      (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hS : Sim p (virtFrame nR nQ (r.core.ptrs p.base) R r) r v :=
    ⟨⟨hreg, hptr, rfl, hmem, him, fun y _ => rfl, fun y _ => rfl, by simp [virtFrame, hvc],
      by simp [virtFrame, hvw]⟩, hh, hvh, by rw [hpc, hvpc]; ring⟩
  exact reloc_sim_cellsF _ _ _ _ X hE ⟨hb, hq⟩ hU hlit hX t Y r v hS hB hXY hR hht

/-- **One inner run**: the subroutine at 1612 (zero the renamed registers, run the relocated `Pre₃` in
the window around `b`), returning to 1582. -/
lemma inner_run (Pre₃ : Program) (n3 X3 : ℕ) (hU : UsesBelow Pre₃ n3 n3) (hlit : LitBound Pre₃ X3) (hX : 1 ≤ X3)
    (Q : Program) (hEz : Embeds Q (zeroRegs 300 300 n3 n3) 1612)
    (hEi : Embeds Q (reloc ⟨1612 + 2 * n3, 300, 300, 59, 62, 1582⟩ Pre₃) (1612 + 2 * n3))
    (V : State) (hVpc : V.core.pc = 0) (hVh : V.halted = false) (hVw : V.work = 0) (hVc : V.cursor = 0)
    (hVr : ∀ i, V.core.regs i = 0) (hVp : ∀ q, V.core.ptrs q = 0)
    (Y R : ℤ) (hB : PBounded Y V) (hXY : (X3 : ℤ) ≤ Y) (t : ℕ) (hR : Y * 2 ^ t ≤ R)
    (hht : (run Pre₃ V detTape t).halted = true)
    (r : State) (b : ℤ) (hpc : r.core.pc = 1612) (hh : r.halted = false) (h59 : r.core.ptrs 59 = b)
    (hmem : ∀ z, |z| ≤ R → r.core.mem (b + z) = V.core.mem z)
    (him : ∀ z, |z| ≤ R → r.integerMemory (b + z) = V.integerMemory z) :
    ∃ t', t' ≤ 2 * n3 + 2 * t ∧ (run Q r detTape t').core.pc = 1582 ∧ (run Q r detTape t').halted = false ∧
      (run Q r detTape t').work = r.work + t' ∧
      (∀ z, |z| ≤ R → (run Q r detTape t').core.mem (b + z) = (run Pre₃ V detTape t).core.mem z ∧
        (run Q r detTape t').integerMemory (b + z) = (run Pre₃ V detTape t).integerMemory z) ∧
      (∀ y, R < |y - b| → (run Q r detTape t').core.mem y = r.core.mem y ∧
        (run Q r detTape t').integerMemory y = r.integerMemory y) ∧
      (∀ x, x < 300 → x ≠ 62 → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, x < 300 → (run Q r detTape t').core.regs x = r.core.regs x) := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := zeroRegs_run Q 300 300 n3 n3 1612 hEz r hpc hh
  set r1 := run Q r detTape (n3 + n3) with hr1
  have e59 : r1.core.ptrs 59 = b := by rw [z7 59 (fun i _ => by omega), h59]
  have hb' : r1.core.ptrs (RelocParams.base ⟨1612 + 2 * n3, 300, 300, 59, 62, 1582⟩) = b := e59
  obtain ⟨t2, hA, f1, f2, -, fP, fR⟩ := reloc_from ⟨1612 + 2 * n3, 300, 300, 59, 62, 1582⟩ Pre₃ Q n3 n3 X3 Y R t
    r1 V hEi (by show (59 : ℕ) ≠ 62; decide) (fun q _ => ⟨by show 300 + q ≠ 59; omega, by show 300 + q ≠ 62; omega⟩) hU hlit
    (by exact_mod_cast hX) hXY (by rw [z1]; show 1612 + n3 + n3 = 1612 + 2 * n3; ring) z2 hVpc hVh hVw hVc
    (fun i hi => by rw [z4 i hi, hVr]) (fun q hq => by rw [z5 q hq, hVp])
    (fun z hz => by rw [hb', z8]; exact hmem z hz) (fun z hz => by rw [hb', z9]; exact him z hz) hB hR hht
  rw [hb'] at hA
  obtain ⟨-, -, -, aM, aI, aMo, aIo, -, aW⟩ := hA
  simp only [virtFrame] at aM aI aMo aIo aW
  have hw2 := run_work Q r1 detTape t2 f2
  have hwv := work_le Pre₃ V detTape t
  rw [hVw] at hwv
  refine ⟨(n3 + n3) + t2, by omega, ?_⟩
  rw [run_add, ← hr1]
  refine ⟨f1, f2, by rw [hw2, z3]; ring, fun z hz => ⟨aM z hz, aI z hz⟩,
    fun y hy => ⟨by rw [aMo y hy, z8], by rw [aIo y hy, z9]⟩,
    fun x hx h62 => by rw [fP x (fun q _ => by show x ≠ 300 + q; omega) h62, z7 x (fun i _ => by omega)],
    fun x hx => by rw [fR x (fun i _ => by show x ≠ 300 + i; omega), z6 x (fun i _ => by omega)]⟩

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- The final `halt`. -/
lemma op_halt (s : State) (hpc : s.core.pc = 1611) (hh : s.halted = false) :
    (run Q s detTape 1).halted = true ∧ (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧ (run Q s detTape 1).work = s.work + 1 := by
  have hf : Q[s.core.pc]? = some Instr.halt := by
    rw [hpc]; exact hE 1611 _ (emb_opre12 c0 Cb K Cp X3 1 _ rfl)
  rw [show run Q s detTape 1 = step Q detTape s by simp [run], PNormRegLib.step_eq_exec Q detTape s _ hh hf]
  simp [exec]

end DetANN.Thm11

-- ===== T11_PreD2 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

/-- The windows `b₀ + v S + [-R₃, R₃]`, `v < dp`. -/
def Win (b0 S R3 : ℤ) (dp : ℕ) (z : ℤ) : Prop := ∃ v : ℕ, v < dp ∧ |z - (b0 + (v : ℤ) * S)| ≤ R3

lemma win_apart (b0 R3 : ℤ) (hR3 : 0 ≤ R3) (v v' : ℕ) (hne : v ≠ v') (y : ℤ)
    (hy : |y - (b0 + (v' : ℤ) * (2 * R3 + 1))| ≤ R3) : R3 < |y - (b0 + (v : ℤ) * (2 * R3 + 1))| := by
  rw [abs_le] at hy
  rcases lt_or_gt_of_ne hne with h | h
  · have : (v : ℤ) * (2 * R3 + 1) + (2 * R3 + 1) ≤ (v' : ℤ) * (2 * R3 + 1) := by
      have := mul_le_mul_of_nonneg_right (show (v : ℤ) + 1 ≤ v' by exact_mod_cast h) (by linarith : (0 : ℤ) ≤ 2 * R3 + 1)
      linarith
    rw [abs_of_pos (by linarith)]; linarith
  · have : (v' : ℤ) * (2 * R3 + 1) + (2 * R3 + 1) ≤ (v : ℤ) * (2 * R3 + 1) := by
      have := mul_le_mul_of_nonneg_right (show (v' : ℤ) + 1 ≤ v by exact_mod_cast h) (by linarith : (0 : ℤ) ≤ 2 * R3 + 1)
      linarith
    rw [abs_of_neg (by linarith)]; linarith

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 1000000 in
/-- **Phases D and E.** -/
lemma phaseDE (Pre₃ : Program) (n3 : ℕ) (hU : UsesBelow Pre₃ n3 n3) (hlit : LitBound Pre₃ X3) (hX : 1 ≤ X3)
    (hEz : Embeds Q (zeroRegs 300 300 n3 n3) 1612)
    (hEi : Embeds Q (reloc ⟨1612 + 2 * n3, 300, 300, 59, 62, 1582⟩ Pre₃) (1612 + 2 * n3))
    (dp : ℕ) (V : ℕ → State) (tv : ℕ → ℕ) (T : ℕ) (Y3 b0 R3 : ℤ) (hR3 : 0 ≤ R3) (hXY : (X3 : ℤ) ≤ Y3)
    (hV : ∀ v < dp, (V v).core.pc = 0 ∧ (V v).halted = false ∧ (V v).work = 0 ∧ (V v).cursor = 0 ∧
      (∀ i, (V v).core.regs i = 0) ∧ (∀ q, (V v).core.ptrs q = 0) ∧ PBounded Y3 (V v) ∧
      Y3 * 2 ^ tv v ≤ R3 ∧ (run Pre₃ (V v) detTape (tv v)).halted = true ∧ tv v ≤ T)
    (s : State) (hpc : s.core.pc = 1578) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h5 : s.core.ptrs 5 = dp) (h57 : s.core.ptrs 57 = b0)
    (h58 : s.core.ptrs 58 = 2 * R3 + 1) (hb0 : 15 + R3 ≤ b0)
    (hwin : ∀ v < dp, ∀ z, |z| ≤ R3 → s.core.mem (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (V v).core.mem z ∧
      s.integerMemory (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (V v).integerMemory z) :
    ∃ u, u ≤ 31 + dp * (7 + 2 * n3 + 2 * T) ∧ (run Q s detTape u).halted = true ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ v < dp, ∀ z, |z| ≤ R3 →
        (run Q s detTape u).core.mem (b0 + (v : ℤ) * (2 * R3 + 1) + z) =
          (run Pre₃ (V v) detTape (tv v)).core.mem z ∧
        (run Q s detTape u).integerMemory (b0 + (v : ℤ) * (2 * R3 + 1) + z) =
          (run Pre₃ (V v) detTape (tv v)).integerMemory z) ∧
      (∀ z, ¬ Win b0 (2 * R3 + 1) R3 dp z → (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (∀ z, ¬ Win b0 (2 * R3 + 1) R3 dp z → z < 2 ∨ 14 < z →
        (run Q s detTape u).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape u).integerMemory 2 = s.core.ptrs 3 ∧ (run Q s detTape u).integerMemory 3 = s.core.ptrs 4 ∧
      (run Q s detTape u).integerMemory 4 = s.core.ptrs 5 ∧ (run Q s detTape u).integerMemory 5 = s.core.ptrs 51 ∧
      (run Q s detTape u).integerMemory 6 = s.core.ptrs 52 ∧ (run Q s detTape u).integerMemory 7 = s.core.ptrs 8 ∧
      (run Q s detTape u).integerMemory 8 = s.core.ptrs 7 ∧ (run Q s detTape u).integerMemory 9 = s.core.ptrs 46 ∧
      (run Q s detTape u).integerMemory 10 = s.core.ptrs 57 ∧
      (run Q s detTape u).integerMemory 11 = s.core.ptrs 58 ∧
      (run Q s detTape u).integerMemory 12 = s.core.ptrs 36 ∧
      (run Q s detTape u).integerMemory 13 = s.core.ptrs 40 ∧
      (run Q s detTape u).integerMemory 14 = s.core.ptrs 15 := by
  set S := 2 * R3 + 1 with hS
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ := pid_init Q c0 Cb K Cp X3 hE s hpc hh h0 h1 h2
  set s1 := run Q s detTape 2 with hs1
  -- the invariant of the window loop
  let Inv : ℕ → State → Prop := fun v st =>
    st.core.ptrs 23 = (v : ℤ) ∧ st.core.ptrs 59 = b0 + (v : ℤ) * S ∧
    (∀ x, x < 300 → x ∉ ({20, 23, 59, 62} : Finset ℕ) → st.core.ptrs x = s.core.ptrs x) ∧
    (∀ x, x < 300 → st.core.regs x = s.core.regs x) ∧
    (∀ v' < dp, v' < v → ∀ z, |z| ≤ R3 →
      st.core.mem (b0 + (v' : ℤ) * S + z) = (run Pre₃ (V v') detTape (tv v')).core.mem z ∧
      st.integerMemory (b0 + (v' : ℤ) * S + z) = (run Pre₃ (V v') detTape (tv v')).integerMemory z) ∧
    (∀ v' < dp, v ≤ v' → ∀ z, |z| ≤ R3 →
      st.core.mem (b0 + (v' : ℤ) * S + z) = (V v').core.mem z ∧
      st.integerMemory (b0 + (v' : ℤ) * S + z) = (V v').integerMemory z) ∧
    (∀ z, ¬ Win b0 S R3 dp z → st.core.mem z = s.core.mem z ∧ st.integerMemory z = s.integerMemory z)
  have hInv0 : Inv 0 s1 := ⟨a3, by rw [a4, h57]; simp,
    fun x _ hx => a5 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx), fun x _ => by rw [a6],
    fun v' _ h => absurd h (by omega), fun v' hv' _ z hz => by rw [a7, a8]; exact hwin v' hv' z hz,
    fun z _ => by rw [a7, a8]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨u2, hu2, b1, b2, b3, bI⟩ := loop11 (Q := Q) (H := 1580) Inv dp (7 + 2 * n3 + 2 * T)
    (fun v st hv iv hpc' hh' => by
      obtain ⟨i23, i59, iP, iR, iD, iU, iO⟩ := iv
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ := ip_head Q c0 Cb K Cp X3 hE st hpc' hh'
        ((iP 0 (by norm_num) (by decide)).trans h0) ((iP 1 (by norm_num) (by decide)).trans h1)
        ((iP 2 (by norm_num) (by decide)).trans h2) (by rw [i23, iP 5 (by norm_num) (by decide), h5]; exact_mod_cast hv)
      set st1 := run Q st detTape 2 with hst1
      obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10⟩ := hV v hv
      obtain ⟨t', ht', d1, d2, d3, dW, dO, dP, dR⟩ := inner_run Pre₃ n3 X3 hU hlit hX Q hEz hEi (V v) V1 V2 V3 V4
        V5 V6 Y3 R3 V7 hXY (tv v) V8 V9 st1 (b0 + (v : ℤ) * S) c1 c2 (by rw [c3, i59])
        (fun z hz => by rw [c5]; exact (iU v hv le_rfl z hz).1) (fun z hz => by rw [c6]; exact (iU v hv le_rfl z hz).2)
      set st2 := run Q st1 detTape t' with hst2
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := ret3 Q c0 Cb K Cp X3 hE st2 d1 d2
        (by rw [dP 0 (by norm_num) (by norm_num), c3]; exact (iP 0 (by norm_num) (by decide)).trans h0)
        (by rw [dP 1 (by norm_num) (by norm_num), c3]; exact (iP 1 (by norm_num) (by decide)).trans h1)
        (by rw [dP 2 (by norm_num) (by norm_num), c3]; exact (iP 2 (by norm_num) (by decide)).trans h2)
      refine ⟨2 + t' + 3, by linarith only [ht', V10], ?_⟩
      rw [run_add, run_add, ← hst1, ← hst2]
      refine ⟨e1, e2, by rw [e9, d3, c7]; ring, ?_, ?_, fun x hx hn => ?_, fun x hx => ?_, fun v' hv' h z hz => ?_,
        fun v' hv' h z hz => ?_, fun z hz => ?_⟩
      · rw [e3, dP 23 (by norm_num) (by norm_num), c3, i23]; push_cast; ring
      · rw [e4, dP 59 (by norm_num) (by norm_num), c3, i59, dP 58 (by norm_num) (by norm_num), c3,
          iP 58 (by norm_num) (by decide), h58]; push_cast; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [e5 x hn.2.1 hn.2.2.1, dP x hx hn.2.2.2, c3, iP x hx (by simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])]
      · rw [e6, dR x hx, c4, iR x hx]
      · rw [e7, e8]
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        · have hfar := win_apart b0 R3 hR3 v v' (by omega) _ (by rw [add_sub_cancel_left]; exact hz)
          rw [(dO _ hfar).1, (dO _ hfar).2, c5, c6]; exact iD v' hv' h z hz
        · exact dW z hz
      · rw [e7, e8]
        have hfar := win_apart b0 R3 hR3 v v' (by omega) _ (by rw [add_sub_cancel_left]; exact hz)
        rw [(dO _ hfar).1, (dO _ hfar).2, c5, c6]; exact iU v' hv' (by omega) z hz
      · rw [e7, e8]
        have hfar : R3 < |z - (b0 + (v : ℤ) * S)| := by
          by_contra hc; push_neg at hc; exact hz ⟨v, hv, hc⟩
        rw [(dO _ hfar).1, (dO _ hfar).2, c5, c6]; exact iO z hz)
    dp 0 s1 (by omega) hInv0 a1 a2
  obtain ⟨i23, i59, iP, iR, iD, -, iO⟩ := bI
  set s2 := run Q s1 detTape u2 with hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, _⟩ :=
    ip_exit Q c0 Cb K Cp X3 hE s2 b1 b2 ((iP 0 (by norm_num) (by decide)).trans h0)
      ((iP 1 (by norm_num) (by decide)).trans h1) ((iP 2 (by norm_num) (by decide)).trans h2)
      (by rw [i23, iP 5 (by norm_num) (by decide), h5])
  set s3 := run Q s2 detTape 27 with hs3
  obtain ⟨g1, g2, g3, g4⟩ := op_halt Q c0 Cb K Cp X3 hE s3 f1 f2
  refine ⟨2 + u2 + 27 + 1, by linarith only [hu2], ?_⟩
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3]
  have pp : ∀ x, x < 300 → x ∉ ({20, 23, 59, 62} : Finset ℕ) → s2.core.ptrs x = s.core.ptrs x := iP
  refine ⟨g1, by rw [g4, f21, b3, a9]; ring, fun v hv z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hvS : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
    have hz' := (abs_le.1 hz).1
    have := iD v hv hv z hz
    rw [g2, g3, f6, f20 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact this
  · rw [g2, f6]; exact (iO z hz).1
  · rw [g3, f20 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]; exact (iO z hz).2
  · rw [g3, f7, pp 3 (by norm_num) (by decide)]
  · rw [g3, f8, pp 4 (by norm_num) (by decide)]
  · rw [g3, f9, pp 5 (by norm_num) (by decide)]
  · rw [g3, f10, pp 51 (by norm_num) (by decide)]
  · rw [g3, f11, pp 52 (by norm_num) (by decide)]
  · rw [g3, f12, pp 8 (by norm_num) (by decide)]
  · rw [g3, f13, pp 7 (by norm_num) (by decide)]
  · rw [g3, f14, pp 46 (by norm_num) (by decide)]
  · rw [g3, f15, pp 57 (by norm_num) (by decide)]
  · rw [g3, f16, pp 58 (by norm_num) (by decide)]
  · rw [g3, f17, pp 36 (by norm_num) (by decide)]
  · rw [g3, f18, pp 40 (by norm_num) (by decide)]
  · rw [g3, f19, pp 15 (by norm_num) (by decide)]

end DetANN.Thm11

-- ===== T11_PreFinal =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

lemma two_pow_clog_lt (d : ℕ) (hd : 1 ≤ d) : 2 ^ Nat.clog 2 d < 2 * d := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h
  · simp
  · have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hk : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 d = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
    rw [hj] at this ⊢; rw [pow_succ]; simp only [Nat.pred_succ] at this; omega

lemma not_win_of_lt (b0 R3 z : ℤ) (dp : ℕ) (hR3 : 0 ≤ R3) (hz : z < b0 - R3) :
    ¬ Win b0 (2 * R3 + 1) R3 dp z := by
  rintro ⟨v, -, hv⟩
  have h1 := (abs_le.1 hv).1
  have h2 : (0 : ℤ) ≤ (v : ℤ) * (2 * R3 + 1) := mul_nonneg (by positivity) (by (first | omega | linarith))
  (first | omega | linarith)

lemma idx2_lt (a b A B : ℕ) (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  nlinarith

/-- The realised constant is at most `2 c₀ + 1`: `m` is minimal, so `2^{m-1} τ² < c₀ p₀` when `m > 0`,
and `C₀ = τ²/p₀ ≤ 1` when `m = 0`. -/
lemma runC0_le {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (m c0 : ℕ) (hp : 0 < momentOrder (diffSet k P).card (2 ^ k))
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) <
      (c0 : ℝ) * (momentOrder (diffSet k P).card (2 ^ k) : ℝ)) :
    runC0 k P ε m ≤ 2 * c0 + 1 := by
  unfold runC0
  have hp' : (0 : ℝ) < (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by exact_mod_cast hp
  have hτ : annTau ε ^ 2 = tauOf ε * tauOf ε := by rw [tauOf_eq]; ring
  have hτ0 : 0 ≤ tauOf ε * tauOf ε := mul_self_nonneg _
  have hτ1 : tauOf ε * tauOf ε ≤ 1 := by
    have h1 : tauOf ε ≤ 1 := by
      unfold tauOf
      have : ε * ε ≤ 1 := by nlinarith
      nlinarith
    have h0 : 0 ≤ tauOf ε := by unfold tauOf; positivity
    nlinarith
  rw [div_le_iff₀ hp', hτ]
  have hc : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    rw [pow_zero, one_mul]
    nlinarith
  · have h := hmin (m - 1) (by omega)
    have e : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    nlinarith

set_option maxHeartbeats 8000000 in
/-- **P, assembled.** -/
lemma preAll (Pre₃ Qry₃ : Program) (n3 X3 : ℕ) (hU : UsesBelow Pre₃ n3 n3) (hlit : LitBound Pre₃ X3)
    (hX : 1 ≤ X3) (C : ℝ) (K Cp Cb : ℕ) (hC : 1 < C) (hCb : C ≤ Cb) (hIS : InnerSpec Pre₃ Qry₃ C K Cp)
    (C₀s : ℝ) (hbal : ∀ C₀ : ℝ, C₀s ≤ C₀ → ∀ (d n k : ℕ), d ≤ 2 ^ k → 2 ≤ n →
      ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
        ∀ ε : ℝ, 0 < ε → ε < 1 → IsBalancedBlockSystem (annTau ε) (paddedSet k P) (annBlocks C₀ k P ε))
    (c0 : ℕ) (hc0 : C₀s ≤ c0) (d n : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (hP : Function.Injective P) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (T t m : ℕ) (C₀ : ℝ), (c0 : ℝ) ≤ C₀ ∧ C₀ ≤ 2 * c0 + 1 ∧
      (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape T).halted = true ∧
      (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape T).work = T ∧
      T ≤ TA c0 n d ε + 2 * t + TB Cb K Cp n (dpOf d) (16 ^ walkLen ε) (2 ^ m) (ε * (1 / 100)) +
        (n * Bpt (Nat.clog 2 d) (2 ^ m) (16 ^ walkLen ε) + 1) +
        (31 + 2 ^ Nat.clog 2 d * (7 + 2 * n3 + 2 * 2 ^ cB Cb K Cp n (16 ^ walkLen ε * 2 ^ m) (ε * (1 / 100)))) ∧
      t + (n + 1) * TE (2 ^ m) (Nat.clog 2 d) ≤ 2 ^ JA c0 n d ε ∧
      (∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) <
        (c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ)) ∧
      OuterStored Pre₃ X3 (innerQT Cp C₀ (Nat.clog 2 d) P ε) P ε C₀ (Nat.clog 2 d)
        (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape T) := by
  have hCp := cp_pos hIS
  have hE := emb_preMain Pre₃ n3 c0 Cb K Cp X3
  have hEz := emb_preZero Pre₃ n3 c0 Cb K Cp X3
  have hEi := emb_preInner Pre₃ n3 c0 Cb K Cp X3
  obtain ⟨u, t, m, wB, bT, RT, R3, hRT, hR3, hu, htJ, hq, hmin, hpc, hh, hw, q0, q1, q2, q3, q4, q5, q7, q8,
    q15, q36, q40, q46, q51, q52, q57, q58, hwin, hIb, hIb1, hsg, hpz, hXb, hXR, hrb, hwt, hwl, hinp, hI0, hI1,
    g1, g2, g3, g4, g5, g6⟩ := outer_pre_stage_abc _ c0 Cb K Cp X3 hE hCp n d hn hd hdn P hP ε hε hε1
  set k := Nat.clog 2 d with hk
  have hdpk : dpOf d = 2 ^ k := rfl
  rw [hdpk] at q5 q40 hwl g2 hXb hXR
  set Q := outerPre Pre₃ n3 c0 Cb K Cp X3 with hQ
  set s := run Q (inputState P ε) detTape u with hs
  have hp0 := p0_pos k P hn
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = runC0 k P ε m := ⟨_, rfl⟩
  have hL : annReps C₀ k P ε = 2 ^ m := by rw [hC₀]; exact annReps_runC0 k P ε hε m hp0
  have hτe := tauOf_eq ε
  have hδe : ε * (1 / 100) = ε / 100 := by ring
  have hc0C : (c0 : ℝ) ≤ C₀ := by
    rw [hC₀]; unfold runC0
    have hp' : (0 : ℝ) < (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by exact_mod_cast hp0
    rw [le_div_iff₀ hp', show annTau ε ^ 2 = tauOf ε * tauOf ε by rw [hτe]; ring]
    exact hq
  have hdk : d ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) d
  have hbl := hbal C₀ (le_trans hc0 hc0C) d n k hdk hn P hP ε hε hε1
  have hτ1 : annTau ε < 1 := by
    unfold annTau
    have h2 : ε ^ 2 < 1 := by rw [sq]; exact mul_lt_one_of_nonneg_of_lt_one_left hε.le hε1 hε1.le
    rw [div_lt_one (by norm_num)]; linarith only [h2]
  have hinj : ∀ v, Function.Injective (projDB C₀ k P ε v) := projDB_injective hdk C₀ P hP ε hτ1 hbl
  have hinner := fun v => inner_time Pre₃ Qry₃ C K Cp Cb hC hCb hIS k P (by omega) ε hε hε1 C₀ (2 ^ m) hL
    Nat.one_le_two_pow hinj v
  choose tf htf using hinner
  set c := cB Cb K Cp n (16 ^ walkLen ε * 2 ^ m) (ε * (1 / 100)) with hc
  have htf0 : ∀ v, tf v ≤ 2 ^ c := fun v => by
    have hq0 : ((0 : ℕ) : ℝ) ≤ innerQT Cp C₀ k P ε := by simp only [Nat.cast_zero]; unfold innerQT; positivity
    simpa using (htf v).2 0 hq0
  set Y3 : ℤ := ((n + 16 ^ walkLen ε * 2 ^ m + X3 + 1 : ℕ) : ℤ) with hY3
  have hY0 : (0 : ℤ) ≤ Y3 := by positivity
  have hR3e : R3 = Y3 * 2 ^ (2 ^ c) := hR3
  have hR30 : (0 : ℤ) ≤ R3 := by (first | omega | linarith)
  -- the inner start states and times
  let V : ℕ → State := fun v =>
    if h : v < 2 ^ k then inputState (projDB C₀ k P ε ⟨v, h⟩) (ε / 100) else inputState P ε
  let tv : ℕ → ℕ := fun v => if h : v < 2 ^ k then tf ⟨v, h⟩ else 0
  have hVe : ∀ v (h : v < 2 ^ k), V v = inputState (projDB C₀ k P ε ⟨v, h⟩) (ε / 100) :=
    fun v h => dif_pos h
  have htve : ∀ v (h : v < 2 ^ k), tv v = tf ⟨v, h⟩ := fun v h => dif_pos h
  have hMd : ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℤ) ≤ Y3 := by
    rw [hL, hY3]; exact_mod_cast (by omega : 16 ^ walkLen ε * 2 ^ m ≤ n + 16 ^ walkLen ε * 2 ^ m + X3 + 1)
  have hV : ∀ v < 2 ^ k, (V v).core.pc = 0 ∧ (V v).halted = false ∧ (V v).work = 0 ∧ (V v).cursor = 0 ∧
      (∀ i, (V v).core.regs i = 0) ∧ (∀ q, (V v).core.ptrs q = 0) ∧ PBounded Y3 (V v) ∧
      Y3 * 2 ^ tv v ≤ R3 ∧ (run Pre₃ (V v) detTape (tv v)).halted = true ∧ tv v ≤ 2 ^ c := by
    intro v hv
    rw [hVe v hv, htve v hv]
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, inp_bounded _ _ _ ?_ hMd, ?_, (htf _).1, htf0 _⟩
    · rw [hY3]; exact_mod_cast (by omega : n ≤ n + 16 ^ walkLen ε * 2 ^ m + X3 + 1)
    · rw [hR3e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (htf0 _)) hY0
  have hb0 : 15 + R3 ≤ bT + RT + R3 + 1 := by
    have : (0 : ℤ) ≤ ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ (n : ℤ) := by positivity
    (first | omega | linarith)
  have hwinV : ∀ v : ℕ, v < 2 ^ k → ∀ z : ℤ, |z| ≤ R3 →
      s.core.mem (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) = (V v).core.mem z ∧
      s.integerMemory (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) = (V v).integerMemory z := by
    intro v hv z hz
    have h := hwin v hv z hz
    have e := inner_eq k P ε hε m hp0 ⟨v, hv⟩ (ε * (1 / 100))
    rw [hVe v hv, ← hδe, hC₀, ← e]
    exact h
  obtain ⟨u2, hu2, hh2, hw2, hwin2, hmF, hiF, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ :=
    phaseDE Q c0 Cb K Cp X3 hE Pre₃ n3 hU hlit hX hEz hEi (2 ^ k) V tv (2 ^ c) Y3 (bT + RT + R3 + 1) R3 hR30
      (by rw [hY3]; exact_mod_cast (by omega : X3 ≤ n + 16 ^ walkLen ε * 2 ^ m + X3 + 1)) hV s hpc hh q0 q1 q2 q5 q57 q58 hb0 hwinV
  set sF := run Q s detTape u2 with hsF
  have hrun : run Q (inputState P ε) detTape (u2 + u) = sF := by
    rw [hsF, hs]; simp only [run, Function.iterate_add_apply]
  have hRT1 : (1 : ℤ) ≤ RT := by
    rw [hRT]; unfold RTA
    have h2 : (1 : ℤ) ≤ 2 ^ (2 ^ JA c0 n d ε) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℤ) ≤ (n : ℤ) + ((dpOf d : ℕ) : ℤ) + 3 := by
      have : (0 : ℤ) ≤ ((dpOf d : ℕ) : ℤ) := by positivity
      have : (0 : ℤ) ≤ (n : ℤ) := by positivity
      (first | omega | linarith)
    exact h3.trans (le_mul_of_one_le_right (by linarith only [h3]) h2)
  have hW0 : (0 : ℤ) ≤ ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ) := by positivity
  have hk0 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hlow : 15 ≤ bT - RT := by (first | omega | linarith)
  -- frames of phases D/E below `W_v`
  have fM : ∀ z, z ≤ bT + RT → sF.core.mem z = s.core.mem z := fun z hz =>
    hmF z (not_win_of_lt _ R3 z (2 ^ k) hR30 (by (first | omega | linarith)))
  have fI : ∀ z, z ≤ bT + RT → 14 < z → sF.integerMemory z = s.integerMemory z := fun z hz h14 =>
    hiF z (not_win_of_lt _ R3 z (2 ^ k) hR30 (by (first | omega | linarith))) (Or.inr h14)
  have fI01 : ∀ z, z < 2 → 0 ≤ z → sF.integerMemory z = s.integerMemory z := fun z hz h0 =>
    hiF z (not_win_of_lt _ R3 z (2 ^ k) hR30 (by (first | omega | linarith))) (Or.inl hz)
  have hC0up : C₀ ≤ 2 * c0 + 1 := by rw [hC₀]; exact runC0_le k P ε hε hε1 m c0 hp0 hmin
  refine ⟨u2 + u, t, m, C₀, hc0C, hC0up, ?_, ?_, ?_, htJ, hmin, ?_⟩
  · rw [hrun]; exact hh2
  · rw [hrun, hw2, hw]; ring
  · have := add_le_add hu hu2
    (first | omega | linarith)
  rw [hrun]
  -- the stored state
  have o1 : sF.integerMemory 0 = n := (fI01 0 (by norm_num) le_rfl).trans hI0
  have o2 : sF.integerMemory 1 = d := (fI01 1 (by norm_num) (by norm_num)).trans hI1
  have oRows : ∀ i : Fin n, sF.integerMemory (64 + ((i : ℕ) : ℤ)) = 1 + (i : ℤ) * d := by
    intro i
    have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
    rw [fI _ (by linarith) (by have : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
                               (first | omega | linarith))]
    exact hrb i i.isLt
  have oWalk : ∀ (v : Fin (2 ^ k)) (w : Fin (16 ^ walkLen ε)),
      sF.integerMemory (wB + ((v : ℕ) * 16 ^ walkLen ε + w : ℕ)) =
        ((annTuples k ε v (finFunctionFinEquiv.symm w) : ℕ) : ℤ) := by
    intro v w
    have h1 : (v : ℕ) * 16 ^ walkLen ε + w < 2 ^ k * 16 ^ walkLen ε := idx2_lt _ _ _ _ v.isLt w.isLt
    have h2 : (((v : ℕ) * 16 ^ walkLen ε + w : ℕ) : ℤ) < ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ) := by
      exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ (((v : ℕ) * 16 ^ walkLen ε + w : ℕ) : ℤ) := by positivity
    rw [fI _ (by (first | omega | linarith)) (by (first | omega | linarith))]
    exact hwt v w
  have oWL : ∀ j : Fin (2 ^ k), sF.integerMemory (wB + ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ) + ((j : ℕ) : ℤ)) =
      ((j : ℕ) : ℤ) * (annReps C₀ k P ε : ℤ) := by
    intro j
    have hj : ((j : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    rw [fI _ (by (first | omega | linarith)) (by (first | omega | linarith)), hL]
    exact hwl j j.isLt
  have oInp : ∀ (i : Fin n) (c' : Fin d), sF.core.mem (1 + (((i : ℕ) * d + c' : ℕ) : ℤ)) = P i c' := by
    intro i c'
    have h1 : (i : ℕ) * d + c' < n * d := idx2_lt _ _ _ _ i.isLt c'.isLt
    have h2 : (((i : ℕ) * d + c' : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast h1
    rw [fM _ (by (first | omega | linarith))]
    exact hinp i c'
  have oSigns : ∀ (ℓ : Fin (annReps C₀ k P ε)) (r : Fin (2 ^ k)),
      sF.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r))) = signOf (annSigns C₀ k P ε ℓ r) := by
    intro ℓ r
    have hl0 : (0 : ℤ) ≤ (ℓ : ℤ) * 2 ^ k + r := by positivity
    have hk1 : (0 : ℤ) ≤ (2 ^ k : ℤ) := by positivity
    rw [fM _ (by (first | omega | linarith)), annSigns_eq, gSigns_cast k (annTau ε) _ _ hL ℓ r, ← hτe]
    have h := hsg (Fin.cast hL ℓ) r
    rw [Fin.val_cast] at h
    exact h
  have oPad : ∀ r : ℕ, d ≤ r → r < 2 ^ k → sF.core.mem (bT + (-1 - (r : ℤ))) = 0 := by
    intro r hr1 hr2
    have : (0 : ℤ) ≤ (r : ℤ) := by positivity
    rw [fM _ (by (first | omega | linarith))]
    exact hpz r hr1 hr2
  have oX : ∃ X : ℤ, LitBound (Supplement.Thm32.ev 0) X ∧ 1 ≤ X ∧
      (∀ z : ℤ, |z| ≤ RT → |sF.integerMemory (bT + z)| ≤ X) ∧
      X * 2 ^ (82 * (annReps C₀ k P ε * 2 ^ k * (1 + k))) ≤ RT := by
    refine ⟨((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) k), ?_, ?_, ?_, ?_⟩
    rotate_left
    · have hA : (5 : ℤ) ≤ (n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3 := by
        have : (2 : ℤ) ≤ n := by exact_mod_cast hn
        (first | omega | linarith)
      have hB : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      have hC' : (1 : ℤ) ≤ 2 ^ (n * TE (2 ^ m) k) := one_le_pow₀ (by norm_num)
      have : (n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3 ≤ ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t :=
        le_mul_of_one_le_right (by (first | omega | linarith)) hB
      have : ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t ≤
          ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) k) :=
        le_mul_of_one_le_right (by (first | omega | linarith)) hC'
      (first | omega | linarith)
    · intro z hz
      have hz' := abs_le.1 hz
      rw [fI _ (by (first | omega | linarith)) (by (first | omega | linarith))]
      exact hXb z hz
    · rw [hL]; exact hXR
    · intro q c' hqc
      have h := lit_ev 0 q c' hqc
      have hA : (5 : ℤ) ≤ (n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3 := by
        have : (2 : ℤ) ≤ n := by exact_mod_cast hn
        (first | omega | linarith)
      have hB : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      have hC' : (1 : ℤ) ≤ 2 ^ (n * TE (2 ^ m) k) := one_le_pow₀ (by norm_num)
      have : (n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3 ≤ ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t :=
        le_mul_of_one_le_right (by (first | omega | linarith)) hB
      have : ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t ≤
          ((n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) k) :=
        le_mul_of_one_le_right (by (first | omega | linarith)) hC'
      (first | omega | linarith)
  have oWv : ∀ v : Fin (2 ^ k), ∃ t : ℕ,
      (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape t).halted = true ∧
      (∀ z : ℤ, |z| ≤ R3 →
        sF.core.mem (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape t).core.mem z ∧
        sF.integerMemory (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape t).integerMemory z) ∧
      ∀ t' : ℕ, (t' : ℝ) ≤ innerQT Cp C₀ k P ε →
        ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) * 2 ^ (t + t') ≤ R3 := by
    intro v
    refine ⟨tf v, (htf v).1, fun z hz => ?_, fun t' ht' => ?_⟩
    · have h := hwin2 v v.isLt z hz
      rw [hVe _ v.isLt, htve _ v.isLt] at h
      exact h
    · have h := (htf v).2 t' ht'
      rw [hR3e, hL, show ((n + 16 ^ walkLen ε * 2 ^ m + 1 + X3 : ℕ) : ℤ) = Y3 by rw [hY3]; push_cast; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hY0
  refine ⟨hdk, two_pow_clog_lt d hd, bT, RT, bT + RT + R3 + 1, R3, wB, wB + ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ),
    64, o1, o2, e2.trans q3, e3.trans q4, e4.trans q5, ?_, ?_, e7.trans q8, e8.trans q7, e9.trans q46,
    e10.trans q57, e11.trans q58, e12.trans q36, e13.trans q40, e14.trans q15, oRows, oWalk, oWL, oInp,
    by norm_num, by (first | omega | linarith), by (first | omega | linarith), by (first | omega | linarith), by (first | omega | linarith), by (first | omega | linarith),
    by push_cast at g3 ⊢; (first | omega | linarith), hlow, by (first | omega | linarith), hR30, by (first | omega | linarith),
    ?_, ?_, oSigns, oPad, oX, oWv⟩
  · rw [e5.trans q51, hL]
  · rw [e6.trans q52, hL]
  · rw [fI _ (by (first | omega | linarith)) (by (first | omega | linarith)), hL]; exact hIb
  · rw [fI _ (by (first | omega | linarith)) (by (first | omega | linarith))]; exact hIb1

end DetANN.Thm11

-- ===== T11_Good =====
namespace DetANN.Thm11

section Good

variable {α : Type} (Ad : α → Prop) (Nf Ef : α → ℝ)

/-- `f` is bounded by `N^{a E^b}` on the admissible points, for some constants `a, b`. -/
def Good (f : α → ℝ) : Prop :=
  ∃ a b : ℕ, ∀ x, Ad x → 0 ≤ f x ∧ f x ≤ Nf x ^ ((a : ℝ) * Ef x ^ b)

variable {Ad Nf Ef}

lemma nb_mono (hN : ∀ x, Ad x → 2 ≤ Nf x) (hE : ∀ x, Ad x → 1 ≤ Ef x) {x : α} (hx : Ad x)
    {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    Nf x ^ ((a : ℝ) * Ef x ^ b) ≤ Nf x ^ ((a' : ℝ) * Ef x ^ b') := by
  have hN1 : (1 : ℝ) ≤ Nf x := by linarith [hN x hx]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  have h1 : Ef x ^ b ≤ Ef x ^ b' := pow_le_pow_right₀ (hE x hx) hb
  have h0 : (0 : ℝ) ≤ Ef x ^ b := by have := hE x hx; positivity
  exact mul_le_mul (by exact_mod_cast ha) h1 h0 (by positivity)

lemma nb_nonneg (hN : ∀ x, Ad x → 2 ≤ Nf x) {x : α} (hx : Ad x) (y : ℝ) : 0 ≤ Nf x ^ y := by
  have := hN x hx; positivity

lemma good_mono {f g : α → ℝ} (hf : Good Ad Nf Ef f) (hg : ∀ x, Ad x → 0 ≤ g x ∧ g x ≤ f x) :
    Good Ad Nf Ef g := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, fun x hx => ⟨(hg x hx).1, (hg x hx).2.trans (h x hx).2⟩⟩

lemma good_add (hN : ∀ x, Ad x → 2 ≤ Nf x) (hE : ∀ x, Ad x → 1 ≤ Ef x) {f g : α → ℝ}
    (hf : Good Ad Nf Ef f) (hg : Good Ad Nf Ef g) : Good Ad Nf Ef (fun x => f x + g x) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  refine ⟨max a1 a2 + 1, max b1 b2, fun x hx => ⟨add_nonneg (h1 x hx).1 (h2 x hx).1, ?_⟩⟩
  set A := max a1 a2
  set B := max b1 b2
  set Y := Nf x ^ ((A : ℝ) * Ef x ^ B)
  have hY1 : f x ≤ Y := (h1 x hx).2.trans (nb_mono hN hE hx (le_max_left _ _) (le_max_left _ _))
  have hY2 : g x ≤ Y := (h2 x hx).2.trans (nb_mono hN hE hx (le_max_right _ _) (le_max_right _ _))
  have hY0 : 0 ≤ Y := nb_nonneg hN hx _
  have hN2 := hN x hx
  have hN0 : 0 < Nf x := by linarith
  have hNY : 2 * Y ≤ Nf x * Y := mul_le_mul_of_nonneg_right hN2 hY0
  have e1 : Nf x * Y = Nf x ^ ((1 : ℝ) + A * Ef x ^ B) := by rw [Real.rpow_add hN0, Real.rpow_one]
  have hEB : 1 ≤ Ef x ^ B := one_le_pow₀ (hE x hx)
  have e2 : (1 : ℝ) + A * Ef x ^ B ≤ ((A + 1 : ℕ) : ℝ) * Ef x ^ B := by push_cast; nlinarith
  have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Nf x) e2
  linarith

lemma good_mul (hN : ∀ x, Ad x → 2 ≤ Nf x) (hE : ∀ x, Ad x → 1 ≤ Ef x) {f g : α → ℝ}
    (hf : Good Ad Nf Ef f) (hg : Good Ad Nf Ef g) : Good Ad Nf Ef (fun x => f x * g x) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  refine ⟨a1 + a2, max b1 b2, fun x hx => ⟨mul_nonneg (h1 x hx).1 (h2 x hx).1, ?_⟩⟩
  have hN0 : 0 < Nf x := by linarith [hN x hx]
  have hY1 := (h1 x hx).2.trans (nb_mono hN hE hx (le_refl a1) (le_max_left b1 b2))
  have hY2 := (h2 x hx).2.trans (nb_mono hN hE hx (le_refl a2) (le_max_right b1 b2))
  calc f x * g x ≤ Nf x ^ ((a1 : ℝ) * Ef x ^ max b1 b2) * Nf x ^ ((a2 : ℝ) * Ef x ^ max b1 b2) :=
        mul_le_mul hY1 hY2 (h2 x hx).1 (nb_nonneg hN hx _)
    _ = Nf x ^ (((a1 + a2 : ℕ) : ℝ) * Ef x ^ max b1 b2) := by
        rw [← Real.rpow_add hN0]; push_cast; ring_nf

lemma good_pow (hN : ∀ x, Ad x → 2 ≤ Nf x) (hE : ∀ x, Ad x → 1 ≤ Ef x) {f : α → ℝ}
    (hf : Good Ad Nf Ef f) (j : ℕ) : Good Ad Nf Ef (fun x => f x ^ j) := by
  induction j with
  | zero =>
    refine ⟨0, 0, fun x hx => ⟨by simp, ?_⟩⟩
    simp
  | succ j ih =>
    have := good_mul hN hE ih hf
    simpa [pow_succ] using this

lemma good_lit (hN : ∀ x, Ad x → 2 ≤ Nf x) (c : ℝ) (hc : 0 ≤ c) : Good Ad Nf Ef (fun _ => c) := by
  refine ⟨⌈c⌉₊, 0, fun x hx => ⟨hc, ?_⟩⟩
  have hN2 := hN x hx
  rw [pow_zero, mul_one, Real.rpow_natCast]
  have h1 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have h2 : ((⌈c⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ⌈c⌉₊ := by
    have := (Nat.lt_two_pow_self (n := ⌈c⌉₊)).le
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ ⌈c⌉₊ ≤ Nf x ^ ⌈c⌉₊ := pow_le_pow_left₀ (by norm_num) hN2 _
  linarith

lemma good_N (hN : ∀ x, Ad x → 2 ≤ Nf x) : Good Ad Nf Ef Nf := by
  refine ⟨1, 0, fun x hx => ⟨by linarith [hN x hx], ?_⟩⟩
  simp

/-- `x ≤ 2^x` for real `x ≥ 1`. -/
lemma le_two_rpow (y : ℝ) (hy : 1 ≤ y) : y ≤ (2 : ℝ) ^ y := by
  set j := ⌊y⌋₊ with hj
  have h1 : y < j + 1 := Nat.lt_floor_add_one y
  have h2 : (j : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h3 : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
    have := Nat.lt_two_pow_self (n := j)
    exact_mod_cast this
  have h4 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ y := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  push_cast at h3
  linarith

lemma good_E (hN : ∀ x, Ad x → 2 ≤ Nf x) (hE : ∀ x, Ad x → 1 ≤ Ef x) : Good Ad Nf Ef Ef := by
  refine ⟨1, 1, fun x hx => ⟨by linarith [hE x hx], ?_⟩⟩
  have hE1 := hE x hx
  rw [Nat.cast_one, one_mul, pow_one]
  calc Ef x ≤ (2 : ℝ) ^ Ef x := le_two_rpow _ hE1
    _ ≤ Nf x ^ Ef x := Real.rpow_le_rpow (by norm_num) (hN x hx) (by linarith)

/-- `2^F` is good when `F ≤ a E^b log₂ N`. -/
lemma good_two_rpow (hN : ∀ x, Ad x → 2 ≤ Nf x) (F : α → ℝ) (a b : ℕ)
    (hF : ∀ x, Ad x → F x ≤ a * Ef x ^ b * Real.logb 2 (Nf x)) : Good Ad Nf Ef (fun x => (2 : ℝ) ^ F x) := by
  refine ⟨a, b, fun x hx => ⟨by positivity, ?_⟩⟩
  have hN0 : 0 < Nf x := by linarith [hN x hx]
  calc (2 : ℝ) ^ F x ≤ (2 : ℝ) ^ (Real.logb 2 (Nf x) * (a * Ef x ^ b)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hF x hx])
    _ = Nf x ^ ((a : ℝ) * Ef x ^ b) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN0]

end Good

end DetANN.Thm11

-- ===== T11_TimeBd =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma theta0_sq : theta0 ^ 2 = 25 / 32 := by
  unfold theta0; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma theta0_pow24 : theta0 ^ 24 ≤ 1 / 16 := by
  rw [show 24 = 2 * 12 from rfl, pow_mul, theta0_sq]; norm_num

/-- `16^ℓ ≤ 16 (200/ε)^{24}`. -/
lemma walk16_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : (16 : ℝ) ^ walkLen ε ≤ 16 * (200 * ε⁻¹) ^ 24 := by
  have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
  have hp : 0 < (200 * ε⁻¹) ^ 24 := by positivity
  rcases Nat.eq_zero_or_pos (walkLen ε) with h | h
  · rw [h, pow_zero]
    have : (1 : ℝ) ≤ (200 * ε⁻¹) ^ 24 := one_le_pow₀ (by linarith)
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, walkLen ε = j + 1 := ⟨walkLen ε - 1, by omega⟩
    have hnot : ¬ walkLen ε ≤ j := by omega
    rw [walkLen_le_iff ε hε j] at hnot
    push_neg at hnot
    have h1 : (ε / 200) ^ 24 < (theta0 ^ j) ^ 24 := pow_lt_pow_left₀ hnot (by positivity) (by norm_num)
    have h2 : (theta0 ^ j) ^ 24 = (theta0 ^ 24) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (theta0 ^ 24) ^ j ≤ (1 / 16 : ℝ) ^ j :=
      pow_le_pow_left₀ (by have := theta0_pos; positivity) theta0_pow24 j
    have h4 : (16 : ℝ) ^ j * (1 / 16) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h5 : (16 : ℝ) ^ j * (ε / 200) ^ 24 < 1 := by
      calc (16 : ℝ) ^ j * (ε / 200) ^ 24 < 16 ^ j * (1 / 16) ^ j :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 1 := h4
    have h6 : (ε / 200) ^ 24 * (200 * ε⁻¹) ^ 24 = 1 := by
      rw [← mul_pow, show ε / 200 * (200 * ε⁻¹) = 1 by field_simp, one_pow]
    have h7 : (16 : ℝ) ^ j ≤ (200 * ε⁻¹) ^ 24 := by
      have := mul_lt_mul_of_pos_right h5 hp
      rw [mul_assoc, h6, mul_one, one_mul] at this
      exact this.le
    rw [hj, pow_succ]
    linarith

/-- `p₀ ≤ 5 log₂ n`. -/
lemma p0_le_log (N dp n : ℕ) (hn : 2 ≤ n) (hN : N ≤ n * n) (hd : dp ≤ 2 * n) :
    (momentOrder N dp : ℝ) ≤ 5 * Real.logb 2 n := by
  unfold momentOrder
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hn'
  have hx : (8 * N * dp : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by
    have a1 : (N : ℝ) ≤ n * n := by exact_mod_cast hN
    have a2 : (dp : ℝ) ≤ 2 * n := by exact_mod_cast hd
    have a3 : (0 : ℝ) ≤ N := by positivity
    have a4 : (0 : ℝ) ≤ dp := by positivity
    have : (N : ℝ) * dp ≤ (n * n) * (2 * n) := mul_le_mul a1 a2 a4 (by positivity)
    nlinarith
  have hlog : Real.logb 4 (8 * N * dp) ≤ 2 + 3 / 2 * Real.logb 2 n := by
    rcases (show (0 : ℝ) ≤ 8 * N * dp by positivity).eq_or_lt with h0 | h0
    · rw [← h0, Real.logb_zero]; linarith
    · calc Real.logb 4 (8 * N * dp) ≤ Real.logb 4 (16 * (n : ℝ) ^ 3) :=
            Real.logb_le_logb_of_le (by norm_num) h0 hx
        _ = 2 + 3 / 2 * Real.logb 2 n := by
          have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          rw [Real.logb, Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (16 : ℝ) = 2 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
          field_simp; ring
  have h1 : ⌈Real.logb 4 (8 * N * dp)⌉₊ ≤ ⌈2 + 3 / 2 * Real.logb 2 n⌉₊ := Nat.ceil_mono hlog
  have h2 : (⌈2 + 3 / 2 * Real.logb 2 n⌉₊ : ℝ) < 2 + 3 / 2 * Real.logb 2 n + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h3 : (⌈Real.logb 4 (8 * N * dp)⌉₊ : ℝ) ≤ ⌈2 + 3 / 2 * Real.logb 2 n⌉₊ := by exact_mod_cast h1
  push_cast
  linarith

/-- `2^m ≤ 1 + 2 c₀ p₀ 10^{12} ε^{-4}` for the minimal `m`. -/
lemma two_pow_m_le (c0 p0 m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) < (c0 : ℝ) * p0) :
    (2 : ℝ) ^ m ≤ 1 + 2 * c0 * p0 * 10 ^ 12 * ε⁻¹ ^ 4 := by
  rcases m with _ | m'
  · simp; positivity
  · have h := hmin m' (by omega)
    have e : (2 : ℝ) ^ m' * (tauOf ε * tauOf ε) = (2 ^ m' * ε ^ 4) / 10 ^ 12 := by unfold tauOf; ring
    rw [e, div_lt_iff₀ (by norm_num)] at h
    have hε4 : 0 < ε ^ 4 := by positivity
    have h2 : (2 : ℝ) ^ m' < c0 * p0 * 10 ^ 12 * ε⁻¹ ^ 4 := by
      rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hε4]; linarith
    have : (0 : ℝ) ≤ 2 * c0 * p0 * 10 ^ 12 * ε⁻¹ ^ 4 := by positivity
    rw [pow_succ]; linarith

/-- `log₂ y ≤ 2 y` for `y ≥ 1`. -/
lemma logb2_le (y : ℝ) (hy : 1 ≤ y) : Real.logb 2 y ≤ 2 * y := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, div_le_iff₀ hl2]
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- `2^{clog₂ ⌈B⌉} ≤ 2B + 3`. -/
lemma two_pow_clogR_le (B : ℝ) (hB : 0 ≤ B) : ((2 ^ clogR B : ℕ) : ℝ) ≤ 2 * B + 3 := by
  unfold clogR
  set j := ⌈B⌉₊ with hj
  have hjB : (j : ℝ) < B + 1 := Nat.ceil_lt_add_one hB
  have h : 2 ^ Nat.clog 2 j ≤ 2 * j + 1 := by
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [Nat.clog_of_right_le_one (by omega)]; omega
    · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < j by omega)
      have hk : 0 < Nat.clog 2 j := Nat.clog_pos (by norm_num) (by omega)
      obtain ⟨i, hi⟩ : ∃ i, Nat.clog 2 j = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
      rw [hi] at h1 ⊢; rw [pow_succ]; simp only [Nat.pred_succ] at h1; omega
  have : ((2 ^ Nat.clog 2 j : ℕ) : ℝ) ≤ 2 * j + 1 := by exact_mod_cast h
  linarith

/-- The parameters the time bound depends on. -/
structure TI where
  n : ℕ
  d : ℕ
  ε : ℝ
  t : ℕ
  m : ℕ
  N : ℕ

/-- Admissible parameters. -/
def TAd (c0 : ℕ) (x : TI) : Prop :=
  2 ≤ x.n ∧ 1 ≤ x.d ∧ x.d ≤ x.n ∧ 0 < x.ε ∧ x.ε < 1 ∧ x.N ≤ x.n * x.n ∧
  x.t + (x.n + 1) * TE (2 ^ x.m) (Nat.clog 2 x.d) ≤ 2 ^ JA c0 x.n x.d x.ε ∧
  ∀ m' : ℕ, m' < x.m → 2 ^ m' * (tauOf x.ε * tauOf x.ε) <
    (c0 : ℝ) * (momentOrder x.N (2 ^ Nat.clog 2 x.d) : ℝ)

section Inst

variable (c0 Cb K Cp n3 : ℕ)

/-- Good quantities on the instance space. -/
abbrev G (f : TI → ℝ) : Prop := Good (TAd c0) (fun x => (x.n : ℝ)) (fun x => x.ε⁻¹) f

lemma tN : ∀ x, TAd c0 x → (2 : ℝ) ≤ (x.n : ℝ) := fun x h => by exact_mod_cast h.1

lemma tE : ∀ x, TAd c0 x → (1 : ℝ) ≤ x.ε⁻¹ := fun x h => (one_le_inv₀ h.2.2.2.1).2 h.2.2.2.2.1.le

lemma gA {f g : TI → ℝ} (hf : G c0 f) (hg : G c0 g) : G c0 (fun x => f x + g x) :=
  good_add (tN c0) (tE c0) hf hg

lemma gM {f g : TI → ℝ} (hf : G c0 f) (hg : G c0 g) : G c0 (fun x => f x * g x) :=
  good_mul (tN c0) (tE c0) hf hg

lemma gP {f : TI → ℝ} (hf : G c0 f) (j : ℕ) : G c0 (fun x => f x ^ j) := good_pow (tN c0) (tE c0) hf j

lemma gL (c : ℝ) (hc : 0 ≤ c) : G c0 (fun _ => c) := good_lit (tN c0) c hc

lemma gMono {f g : TI → ℝ} (hf : G c0 f) (hg : ∀ x, TAd c0 x → 0 ≤ g x ∧ g x ≤ f x) : G c0 g :=
  good_mono hf hg

lemma G_n : G c0 (fun x => (x.n : ℝ)) := good_N (tN c0)

lemma G_e : G c0 (fun x => x.ε⁻¹) := good_E (tN c0) (tE c0)

lemma G_d : G c0 (fun x => (x.d : ℝ)) :=
  gMono c0 (G_n c0) fun x h => ⟨by positivity, by exact_mod_cast h.2.2.1⟩

lemma G_2k : G c0 (fun x => (2 : ℝ) ^ Nat.clog 2 x.d) :=
  gMono c0 (gM c0 (gL c0 2 (by norm_num)) (G_n c0)) fun x h => ⟨by positivity, by
    have := two_pow_clog_le x.d x.n h.2.1 h.2.2.1
    exact_mod_cast this⟩

lemma G_k : G c0 (fun x => ((Nat.clog 2 x.d : ℕ) : ℝ)) :=
  gMono c0 (G_2k c0) fun x _ => ⟨by positivity, by
    have := (Nat.lt_two_pow_self (n := Nat.clog 2 x.d)).le
    exact_mod_cast this⟩

lemma G_2k2 : G c0 (fun x => (2 : ℝ) ^ (Nat.clog 2 x.d / 2)) :=
  gMono c0 (G_2k c0) fun x _ => ⟨by positivity,
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)⟩

lemma G_kmod : G c0 (fun x => ((Nat.clog 2 x.d % 2 : ℕ) : ℝ)) :=
  gMono c0 (gL c0 1 (by norm_num)) fun x _ => ⟨by positivity, by
    have := Nat.mod_lt (Nat.clog 2 x.d) (show 0 < 2 by norm_num)
    have : Nat.clog 2 x.d % 2 ≤ 1 := by omega
    exact_mod_cast this⟩

lemma G_W : G c0 (fun x => (16 : ℝ) ^ walkLen x.ε) :=
  gMono c0 (gM c0 (gL c0 16 (by norm_num)) (gP c0 (gM c0 (gL c0 200 (by norm_num)) (G_e c0)) 24))
    fun x h => ⟨by positivity, walk16_le x.ε h.2.2.2.1 h.2.2.2.2.1⟩

lemma G_l : G c0 (fun x => ((walkLen x.ε : ℕ) : ℝ)) :=
  gMono c0 (G_W c0) fun x _ => ⟨by positivity, by
    have h1 := (Nat.lt_two_pow_self (n := walkLen x.ε)).le
    have h2 : 2 ^ walkLen x.ε ≤ 16 ^ walkLen x.ε := Nat.pow_le_pow_left (by norm_num) _
    have : walkLen x.ε ≤ 16 ^ walkLen x.ε := h1.trans h2
    exact_mod_cast this⟩

/-- `p₀ ≤ 3n` on admissible parameters. -/
lemma p0_le (x : TI) (h : TAd c0 x) : (momentOrder x.N (2 ^ Nat.clog 2 x.d) : ℝ) ≤ 3 * x.n := by
  have := p0_le_3n x.N (2 ^ Nat.clog 2 x.d) x.n (by have := h.1; omega) h.2.2.2.2.2.1
    (two_pow_clog_le x.d x.n h.2.1 h.2.2.1)
  exact_mod_cast this

lemma G_L : G c0 (fun x => (2 : ℝ) ^ x.m) :=
  gMono c0 (gA c0 (gL c0 1 (by norm_num))
      (gM c0 (gM c0 (gL c0 (2 * c0 * 10 ^ 12) (by positivity)) (gM c0 (gL c0 3 (by norm_num)) (G_n c0)))
        (gP c0 (G_e c0) 4)))
    fun x h => ⟨by positivity, by
      have h1 := two_pow_m_le c0 _ x.m x.ε h.2.2.2.1 h.2.2.2.2.2.2.2
      have h2 := p0_le c0 x h
      have h3 : (0 : ℝ) ≤ 2 * c0 * 10 ^ 12 * x.ε⁻¹ ^ 4 := by positivity
      have h4 : 2 * (c0 : ℝ) * (momentOrder x.N (2 ^ Nat.clog 2 x.d) : ℝ) * 10 ^ 12 * x.ε⁻¹ ^ 4 ≤
          2 * c0 * 10 ^ 12 * (3 * x.n) * x.ε⁻¹ ^ 4 := by
        have := mul_le_mul_of_nonneg_left h2 h3
        linarith
      linarith⟩

/-- `BT` with `τ = tauOf ε`, written without division. -/
lemma BT_eq (n dp kk : ℕ) (ε : ℝ) (hε : 0 < ε) :
    BT c0 n dp kk (tauOf ε) =
      ((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * (2 * (n : ℝ) * dp * (1000000 * ε⁻¹ ^ 2)) ^ 13 +
        ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * n * dp * (kk + 1) * (1000000 ^ 2 * ε⁻¹ ^ 4) := by
  unfold BT tauOf
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp

lemma G_2JA : G c0 (fun x => (2 : ℝ) ^ JA c0 x.n x.d x.ε) := by
  have hB : G c0 (fun x => BT c0 x.n (dpOf x.d) (Nat.clog 2 x.d) (tauOf x.ε)) := by
    refine gMono c0 (f := fun x =>
      ((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * (2 * (x.n : ℝ) * (2 : ℝ) ^ Nat.clog 2 x.d *
          (1000000 * x.ε⁻¹ ^ 2)) ^ 13 +
        (((x.n : ℝ) + 2) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * x.n * (2 : ℝ) ^ Nat.clog 2 x.d *
          (((Nat.clog 2 x.d : ℕ) : ℝ) + 1) * (1000000 ^ 2 * x.ε⁻¹ ^ 4))) ?_ ?_
    · exact gA c0 (gM c0 (gL c0 _ (by positivity)) (gP c0 (gM c0 (gM c0 (gM c0 (gL c0 2 (by norm_num))
        (G_n c0)) (G_2k c0)) (gM c0 (gL c0 _ (by norm_num)) (gP c0 (G_e c0) 2))) 13))
        (gM c0 (gM c0 (gM c0 (gM c0 (gM c0 (gA c0 (G_n c0) (gL c0 2 (by norm_num))) (gL c0 _ (by positivity)))
          (G_n c0)) (G_2k c0)) (gA c0 (G_k c0) (gL c0 1 (by norm_num))))
          (gM c0 (gL c0 _ (by norm_num)) (gP c0 (G_e c0) 4)))
    · intro x h
      rw [BT_eq c0 _ _ _ _ h.2.2.2.1]
      have he : (0 : ℝ) ≤ x.ε⁻¹ := by have := h.2.2.2.1; positivity
      refine ⟨by positivity, le_of_eq ?_⟩
      push_cast; ring
  refine gMono c0 (gA c0 (gM c0 (gL c0 2 (by norm_num)) hB) (gL c0 3 (by norm_num))) fun x h => ⟨by positivity, ?_⟩
  have hB0 : 0 ≤ BT c0 x.n (dpOf x.d) (Nat.clog 2 x.d) (tauOf x.ε) := by
    unfold BT tauOf; have := h.2.2.2.1; positivity
  have := two_pow_clogR_le _ hB0
  have e : JA c0 x.n x.d x.ε = clogR (BT c0 x.n (dpOf x.d) (Nat.clog 2 x.d) (tauOf x.ε)) := rfl
  rw [e]
  push_cast at this
  exact this

lemma G_JA : G c0 (fun x => ((JA c0 x.n x.d x.ε : ℕ) : ℝ)) :=
  gMono c0 (G_2JA c0) fun x _ => ⟨by positivity, by
    have := (Nat.lt_two_pow_self (n := JA c0 x.n x.d x.ε)).le
    exact_mod_cast this⟩

lemma G_t : G c0 (fun x => (x.t : ℝ)) :=
  gMono c0 (G_2JA c0) fun x h => ⟨by positivity, by
    have := h.2.2.2.2.2.2.1
    have : x.t ≤ 2 ^ JA c0 x.n x.d x.ε := le_trans (Nat.le_add_right _ _) this
    exact_mod_cast this⟩

/-- `M = 16^ℓ 2^m ≤ α ε^{-28} log₂ n`. -/
lemma M_le (x : TI) (h : TAd c0 x) :
    (16 : ℝ) ^ walkLen x.ε * 2 ^ x.m ≤
      (16 * 200 ^ 24 * (1 + 10 ^ 13 * c0)) * x.ε⁻¹ ^ 28 * Real.logb 2 x.n := by
  obtain ⟨hn, hd, hdn, hε, hε1, hN, -, hmin⟩ := h
  have he : 1 ≤ x.ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
  have hn' : (2 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.logb 2 x.n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hn'
  have hW := walk16_le x.ε hε hε1
  have hm := two_pow_m_le c0 _ x.m x.ε hε hmin
  have hp := p0_le_log x.N (2 ^ Nat.clog 2 x.d) x.n hn hN (two_pow_clog_le x.d x.n hd hdn)
  have he4 : 1 ≤ x.ε⁻¹ ^ 4 := one_le_pow₀ he
  have hc0 : (0 : ℝ) ≤ c0 := by positivity
  have hm' : (2 : ℝ) ^ x.m ≤ (1 + 10 ^ 13 * c0) * x.ε⁻¹ ^ 4 * Real.logb 2 x.n := by
    have a1 : 2 * (c0 : ℝ) * (momentOrder x.N (2 ^ Nat.clog 2 x.d) : ℝ) * 10 ^ 12 * x.ε⁻¹ ^ 4 ≤
        2 * c0 * (5 * Real.logb 2 x.n) * 10 ^ 12 * x.ε⁻¹ ^ 4 := by
      have : (0 : ℝ) ≤ 2 * c0 * 10 ^ 12 * x.ε⁻¹ ^ 4 := by positivity
      nlinarith
    have a2 : (1 : ℝ) ≤ x.ε⁻¹ ^ 4 * Real.logb 2 x.n := one_le_mul_of_one_le_of_one_le he4 hL1
    nlinarith
  have hW0 : (0 : ℝ) ≤ (16 : ℝ) ^ walkLen x.ε := by positivity
  calc (16 : ℝ) ^ walkLen x.ε * 2 ^ x.m ≤ (16 * (200 * x.ε⁻¹) ^ 24) * ((1 + 10 ^ 13 * c0) * x.ε⁻¹ ^ 4 *
        Real.logb 2 x.n) := mul_le_mul hW hm' (by positivity) (by positivity)
    _ = _ := by ring

/-- The super-polynomial factor `(100 Cb/ε)^{MK}`. -/
lemma G_big : G c0 (fun x => (100 * (Cb : ℝ) * x.ε⁻¹) ^ ((16 ^ walkLen x.ε * 2 ^ x.m) * K)) := by
  set α : ℝ := 16 * 200 ^ 24 * (1 + 10 ^ 13 * c0) with hα
  have hα0 : 0 ≤ α := by positivity
  set a : ℕ := ⌈2 * (100 * Cb + 1) * α * K⌉₊ with ha
  refine gMono c0 (good_two_rpow (tN c0)
    (fun x => Real.logb 2 ((100 * Cb + 1) * x.ε⁻¹) * (((16 ^ walkLen x.ε * 2 ^ x.m) * K : ℕ) : ℝ)) a 29 ?_) ?_
  · intro x h
    have he : 1 ≤ x.ε⁻¹ := tE c0 x h
    have hy : 1 ≤ (100 * (Cb : ℝ) + 1) * x.ε⁻¹ := by
      have : (1 : ℝ) ≤ 100 * Cb + 1 := by have : (0 : ℝ) ≤ Cb := by positivity
                                          linarith
      exact one_le_mul_of_one_le_of_one_le this he
    have h1 := logb2_le _ hy
    have h2 := M_le c0 x h
    rw [← hα] at h2
    have hL0 : 0 ≤ Real.logb 2 (x.n : ℝ) := by
      have := tN c0 x h; exact Real.logb_nonneg (by norm_num) (by linarith)
    have hMK : ((((16 ^ walkLen x.ε * 2 ^ x.m) * K : ℕ) : ℝ)) ≤ α * x.ε⁻¹ ^ 28 * Real.logb 2 x.n * K := by
      push_cast; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hl0 : 0 ≤ Real.logb 2 ((100 * Cb + 1) * x.ε⁻¹) := Real.logb_nonneg (by norm_num) hy
    have ha' : 2 * (100 * (Cb : ℝ) + 1) * α * K ≤ a := Nat.le_ceil _
    have e28 : 0 ≤ x.ε⁻¹ ^ 28 := by positivity
    calc Real.logb 2 ((100 * Cb + 1) * x.ε⁻¹) * (((16 ^ walkLen x.ε * 2 ^ x.m) * K : ℕ) : ℝ)
        ≤ (2 * ((100 * Cb + 1) * x.ε⁻¹)) * (α * x.ε⁻¹ ^ 28 * Real.logb 2 x.n * K) :=
          mul_le_mul h1 hMK (by positivity) (by positivity)
      _ = (2 * (100 * (Cb : ℝ) + 1) * α * K) * x.ε⁻¹ ^ 29 * Real.logb 2 x.n := by ring
      _ ≤ (a : ℝ) * x.ε⁻¹ ^ 29 * Real.logb 2 x.n := by
          apply mul_le_mul_of_nonneg_right _ hL0
          exact mul_le_mul_of_nonneg_right ha' (by positivity)
  · intro x h
    have he : 1 ≤ x.ε⁻¹ := tE c0 x h
    have hy : 1 ≤ (100 * (Cb : ℝ) + 1) * x.ε⁻¹ := by
      have : (1 : ℝ) ≤ 100 * Cb + 1 := by have : (0 : ℝ) ≤ Cb := by positivity
                                          linarith
      exact one_le_mul_of_one_le_of_one_le this he
    refine ⟨by positivity, ?_⟩
    have h1 : (100 * (Cb : ℝ) * x.ε⁻¹) ^ ((16 ^ walkLen x.ε * 2 ^ x.m) * K) ≤
        ((100 * Cb + 1) * x.ε⁻¹) ^ ((16 ^ walkLen x.ε * 2 ^ x.m) * K) := by
      apply pow_le_pow_left₀ (by positivity)
      have : (0 : ℝ) ≤ x.ε⁻¹ := by linarith
      nlinarith
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

/-- `xB` without division. -/
lemma xB_eq (n M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    xB Cb K Cp n M (ε * (1 / 100)) =
      (Cp : ℝ) * ((((n : ℝ) + M) * (100 * n * ε⁻¹)) ^ K * (100 * (Cb : ℝ) * ε⁻¹) ^ (M * K)) +
        (M : ℝ) * M * (100 * n * ε⁻¹) * (100 * n * ε⁻¹) * Cp := by
  unfold xB
  simp only [Int.cast_natCast]
  have e : ∀ y : ℝ, y / (ε * (1 / 100)) = 100 * y * ε⁻¹ := fun y => by field_simp
  rw [e, e]

lemma G_2c : G c0 (fun x => (2 : ℝ) ^ cB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100))) := by
  have hx : G c0 (fun x => xB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100))) := by
    refine gMono c0 (f := fun x =>
      (Cp : ℝ) * ((((x.n : ℝ) + (16 : ℝ) ^ walkLen x.ε * 2 ^ x.m) * (100 * x.n * x.ε⁻¹)) ^ K *
          (100 * (Cb : ℝ) * x.ε⁻¹) ^ ((16 ^ walkLen x.ε * 2 ^ x.m) * K)) +
        (16 : ℝ) ^ walkLen x.ε * 2 ^ x.m * ((16 : ℝ) ^ walkLen x.ε * 2 ^ x.m) * (100 * x.n * x.ε⁻¹) *
          (100 * x.n * x.ε⁻¹) * Cp) ?_ ?_
    · have hM := gM c0 (G_W c0) (G_L c0)
      have hne := gM c0 (gM c0 (gL c0 100 (by norm_num)) (G_n c0)) (G_e c0)
      exact gA c0 (gM c0 (gL c0 _ (by positivity)) (gM c0 (gP c0 (gM c0 (gA c0 (G_n c0) hM) hne) K)
        (G_big c0 Cb K)))
        (gM c0 (gM c0 (gM c0 (gM c0 hM hM) hne) hne) (gL c0 _ (by positivity)))
    · intro x h
      rw [xB_eq Cb K Cp _ _ _ h.2.2.2.1]
      have he : (0 : ℝ) ≤ x.ε⁻¹ := by have := h.2.2.2.1; positivity
      refine ⟨by positivity, le_of_eq ?_⟩
      push_cast; ring
  refine gMono c0 (gA c0 (gM c0 (gL c0 2 (by norm_num)) hx) (gL c0 3 (by norm_num))) fun x h => ⟨by positivity, ?_⟩
  have hB0 : 0 ≤ xB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100)) := by
    rw [xB_eq Cb K Cp _ _ _ h.2.2.2.1]; have := h.2.2.2.1; positivity
  have := two_pow_clogR_le _ hB0
  push_cast at this
  exact this

lemma G_c : G c0 (fun x => ((cB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100)) : ℕ) : ℝ)) :=
  gMono c0 (G_2c c0 Cb K Cp) fun x _ => ⟨by positivity, by
    have := (Nat.lt_two_pow_self (n := cB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100)))).le
    exact_mod_cast this⟩

/-- The total time of `preAll`, as a function of the parameters. -/
noncomputable def Ttot (x : TI) : ℕ :=
  TA c0 x.n x.d x.ε + 2 * x.t + TB Cb K Cp x.n (dpOf x.d) (16 ^ walkLen x.ε) (2 ^ x.m) (x.ε * (1 / 100)) +
    (x.n * Bpt (Nat.clog 2 x.d) (2 ^ x.m) (16 ^ walkLen x.ε) + 1) +
    (31 + 2 ^ Nat.clog 2 x.d * (7 + 2 * n3 + 2 * 2 ^ cB Cb K Cp x.n (16 ^ walkLen x.ε * 2 ^ x.m) (x.ε * (1 / 100))))

/-- **The time bound.** -/
lemma G_Ttot : G c0 (fun x => (Ttot c0 Cb K Cp n3 x : ℝ)) := by
  unfold Ttot TA TB Bpt TE
  simp only [dpOf]
  push_cast
  repeat' (first
    | exact G_n c0 | exact G_d c0 | exact G_k c0 | exact G_2k c0 | exact G_2k2 c0 | exact G_kmod c0
    | exact G_l c0 | exact G_W c0 | exact G_JA c0 | exact G_2JA c0 | exact G_t c0 | exact G_L c0
    | exact G_c c0 Cb K Cp | exact G_2c c0 Cb K Cp
    | exact gL c0 _ (by positivity)
    | refine gA c0 ?_ ?_
    | refine gM c0 ?_ ?_)

end Inst

end DetANN.Thm11

-- ===== T11_PreSpec =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma diffSet_card_le {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) :
    (diffSet k P).card ≤ n * n := by
  unfold diffSet
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  simp

theorem outer_pre_spec_pf :
    ∀ (Pre₃ Qry₃ : Program), DetProgram Pre₃ → DetProgram Qry₃ →
      ∀ (n3 X3 : ℕ), UsesBelow Pre₃ n3 n3 → LitBound Pre₃ X3 → 1 ≤ X3 →
        ∀ (C : ℝ) (K Cp Cb : ℕ), 1 < C → C ≤ Cb → InnerSpec Pre₃ Qry₃ C K Cp →
          ∃ c0min : ℕ, ∀ c0 : ℕ, c0min ≤ c0 → ∃ Cm Km : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n →
            ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ∃ (t k : ℕ) (C₀ : ℝ), (c0 : ℝ) ≤ C₀ ∧ C₀ ≤ 2 * c0 + 1 ∧
                  (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t).halted = true ∧
                  ((run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t).work : ℝ) ≤
                    (Cm : ℝ) * (n : ℝ) ^ ((Km : ℝ) * ε⁻¹ ^ Km) ∧
                  ((cellsWritten (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) t).card : ℝ) ≤
                    (Cm : ℝ) * (n : ℝ) ^ ((Km : ℝ) * ε⁻¹ ^ Km) ∧
                  OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k
                    (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t) := by
  intro Pre₃ Qry₃ _ _ n3 X3 hU hlit hX C K Cp Cb hC hCb hIS
  obtain ⟨C₀s, -, hbal⟩ := annBlocks_balanced
  refine ⟨⌈C₀s⌉₊, fun c0 hc0 => ?_⟩
  have hc0' : C₀s ≤ c0 := (Nat.le_ceil C₀s).trans (by exact_mod_cast hc0)
  obtain ⟨a, b, hab⟩ := G_Ttot c0 Cb K Cp n3
  refine ⟨1, max a b, fun d n hd hdn hn P hP ε hε hε1 => ?_⟩
  obtain ⟨T, t, m, C₀, hc0C, hC0up, hh, hw, hT, htJ, hmin, hOS⟩ :=
    preAll Pre₃ Qry₃ n3 X3 hU hlit hX C K Cp Cb hC hCb hIS C₀s hbal c0 hc0' d n hd hdn hn P hP ε hε hε1
  let x : TI := ⟨n, d, ε, t, m, (diffSet (Nat.clog 2 d) P).card⟩
  have hx : TAd c0 x := ⟨hn, hd, hdn, hε, hε1, diffSet_card_le _ P, htJ, hmin⟩
  have hTT : T ≤ Ttot c0 Cb K Cp n3 x := hT
  have hb := (hab x hx).2
  have hmono := nb_mono (tN c0) (tE c0) hx (le_max_left a b) (le_max_right a b)
  have key : (T : ℝ) ≤ (1 : ℕ) * (n : ℝ) ^ (((max a b : ℕ) : ℝ) * ε⁻¹ ^ (max a b)) := by
    have : (T : ℝ) ≤ (Ttot c0 Cb K Cp n3 x : ℝ) := by exact_mod_cast hTT
    rw [Nat.cast_one, one_mul]
    exact this.trans (hb.trans hmono)
  refine ⟨T, Nat.clog 2 d, C₀, hc0C, hC0up, hh, ?_, ?_, hOS⟩
  · rw [hw]; exact key
  · have := cw_card_le (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) T
    exact (by exact_mod_cast this : ((cellsWritten _ _ T).card : ℝ) ≤ T).trans key

end DetANN.Thm11

namespace DetANN

namespace Thm11

open PNormReg PNormRegLib

theorem _root_.solution :
    ∀ (Pre₃ Qry₃ : Program), DetProgram Pre₃ → DetProgram Qry₃ →
      ∀ (n3 X3 : ℕ), UsesBelow Pre₃ n3 n3 → LitBound Pre₃ X3 → 1 ≤ X3 →
        ∀ (C : ℝ) (K Cp Cb : ℕ), 1 < C → C ≤ Cb → InnerSpec Pre₃ Qry₃ C K Cp →
          ∃ c0min : ℕ, ∀ c0 : ℕ, c0min ≤ c0 → ∃ Cm Km : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n →
            ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ∃ (t k : ℕ) (C₀ : ℝ), (c0 : ℝ) ≤ C₀ ∧ C₀ ≤ 2 * c0 + 1 ∧
                  (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t).halted = true ∧
                  ((run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t).work : ℝ) ≤
                    (Cm : ℝ) * (n : ℝ) ^ ((Km : ℝ) * ε⁻¹ ^ Km) ∧
                  ((cellsWritten (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) t).card : ℝ) ≤
                    (Cm : ℝ) * (n : ℝ) ^ ((Km : ℝ) * ε⁻¹ ^ Km) ∧
                  OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k
                    (run (outerPre Pre₃ n3 c0 Cb K Cp X3) (inputState P ε) detTape t) :=
  DetANN.Thm11.outer_pre_spec_pf

end Thm11

end DetANN
