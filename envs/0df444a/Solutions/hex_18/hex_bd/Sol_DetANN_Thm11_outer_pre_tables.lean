-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_tables
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:09:12.923897+00:00
-- url     : https://prove2.me/submissions/c11508c5-1115-4440-910f-56182236c7ba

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
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_93.hex_3e.Thm_DetANN_Thm11_outer_pre_nbr_vertex_s1
import Theorems.hex_ec.hex_b6.Thm_DetANN_Thm11_outer_pre_nbr_vertex_s2

namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep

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

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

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

-- ===== T11_Emb =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN.Supplement.Thm32 DetANN.HPIM.SegStep

lemma emb_of_eq {Q B : Program} (h : Q = B) : Embeds Q B 0 := fun i x hx => by subst h; simpa using hx

lemma emb_trans {Q M B : Program} {o : ℕ} (h1 : Embeds Q M 0) (h2 : Embeds M B o) : Embeds Q B o :=
  fun i x hx => by simpa using h1 (o + i) x (h2 i x hx)

lemma len_opre0 (c0 Cb K Cp X3 : ℕ) : (opre0 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre1 (c0 Cb K Cp X3 : ℕ) : (opre1 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre2 (c0 Cb K Cp X3 : ℕ) : (opre2 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre3 (c0 Cb K Cp X3 : ℕ) : (opre3 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre4 (c0 Cb K Cp X3 : ℕ) : (opre4 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre5 (c0 Cb K Cp X3 : ℕ) : (opre5 c0 Cb K Cp X3).length = 60 := rfl

lemma emb_opre0 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3) 0 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))))))
  simpa only [List.length_append, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre1 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre1 c0 Cb K Cp X3) 60 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))))))
  simpa only [List.length_append, len_opre0, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre5 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre5 c0 Cb K Cp X3) 300 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre6 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre6 c0 Cb K Cp X3) 360 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, Nat.zero_add, Nat.reduceAdd] using h2

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma f11_refl (Wp Wr : Finset ℕ) (Wm Wi : ℤ → Prop) (s : State) : F11 Wp Wr Wm Wi s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma f11_trans {Wp Wr : Finset ℕ} {Wm Wi : ℤ → Prop} {s1 s2 s3 : State} (h1 : F11 Wp Wr Wm Wi s1 s2)
    (h2 : F11 Wp Wr Wm Wi s2 s3) : F11 Wp Wr Wm Wi s1 s3 :=
  ⟨fun y hy => (h2.1 y hy).trans (h1.1 y hy), fun y hy => (h2.2.1 y hy).trans (h1.2.1 y hy),
    fun z hz => (h2.2.2.1 z hz).trans (h1.2.2.1 z hz), fun z hz => (h2.2.2.2 z hz).trans (h1.2.2.2 z hz)⟩

lemma f11_mono {Wp Wr Wp' Wr' : Finset ℕ} {Wm Wi Wm' Wi' : ℤ → Prop} {s s' : State}
    (h : F11 Wp Wr Wm Wi s s') (hp : Wp ⊆ Wp') (hr : Wr ⊆ Wr') (hm : ∀ z, Wm z → Wm' z)
    (hi : ∀ z, Wi z → Wi' z) : F11 Wp' Wr' Wm' Wi' s s' :=
  ⟨fun y hy => h.1 y (fun e => hy (hp e)), fun y hy => h.2.1 y (fun e => hy (hr e)),
    fun z hz => h.2.2.1 z (fun e => hz (hm z e)), fun z hz => h.2.2.2 z (fun e => hz (hi z e))⟩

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

end DetANN.Thm11

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

end T11RelocFAux

-- ===== T11_PreSegA =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- Read `n`, `d`, `ε`; `n > 1`. -/
lemma op_init (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (nv dv : ℤ) (ev : ℝ) (s : State)
    (hpc : s.core.pc = 0) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (fi0 : s.integerMemory (0) = nv)
    (fi1 : s.integerMemory (1) = dv)
    (fr0 : s.core.mem (0) = ev)
    (hb0 : 1 < nv) :
    (run Q s detTape 9).core.pc = 9 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 1 = 1 ∧
      (run Q s detTape 9).core.ptrs 2 = 2 ∧
      (run Q s detTape 9).core.ptrs 3 = nv ∧
      (run Q s detTape 9).core.ptrs 4 = dv ∧
      (run Q s detTape 9).core.ptrs 5 = 1 ∧
      (run Q s detTape 9).core.ptrs 6 = 0 ∧
      (∀ x, x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs 0 = ev ∧
      (run Q s detTape 9).core.regs 1 = (0 : ℝ) ∧
      (∀ x, x ≠ 0 → x ≠ 1 → (run Q s detTape 9).core.regs x = s.core.regs x) ∧
      (run Q s detTape 9).core.mem = s.core.mem ∧
      (run Q s detTape 9).integerMemory = s.integerMemory ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      cellsWritten Q s 9 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 fi0 fi1 fr0 ⊢
  subst hh
  have ei0 : ∀ z, z = 0 → im z = nv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = 1 → im z = dv := fun z hz => hz ▸ fi1
  have er0 : ∀ z, z = 0 → mem z = ev := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 0) hS0 rfl rfl rfl, cw_exec_at (i := 0) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS0 rfl rfl rfl, cw_exec_at (i := 1) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS0 rfl rfl rfl, cw_exec_at (i := 2) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, er0]
  rw [run_exec_at (i := 3) hS0 rfl rfl rfl, cw_exec_at (i := 3) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, er0]
  rw [run_exec_at (i := 4) hS0 rfl rfl rfl, cw_exec_at (i := 4) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, er0]
  rw [run_exec_at (i := 5) hS0 rfl rfl rfl, cw_exec_at (i := 5) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS0 rfl rfl rfl, cw_exec_at (i := 6) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS0 rfl rfl rfl, cw_exec_at (i := 7) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS0 rfl rfl rfl, cw_exec_at (i := 8) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- Double `d'`. -/
lemma pad_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 9) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 < s.core.ptrs 4) :
    (run Q s detTape 4).core.pc = 9 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 5 = 2 * s.core.ptrs 5 ∧
      (run Q s detTape 4).core.ptrs 6 = s.core.ptrs 6 + 1 ∧
      (∀ x, x ≠ 5 → x ≠ 6 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS0 rfl rfl rfl, cw_exec_at (i := 9) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS0 rfl rfl rfl, cw_exec_at (i := 10) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS0 rfl rfl rfl, cw_exec_at (i := 11) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS0 rfl rfl rfl, cw_exec_at (i := 12) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `d ≤ d'`: `τ`, `δ`, the walk threshold, `θ₀`. -/
lemma pad_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 9) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 4 ≤ s.core.ptrs 5) :
    (run Q s detTape 16).core.pc = 28 ∧
      (run Q s detTape 16).halted = false ∧
      (run Q s detTape 16).core.ptrs 7 = 0 ∧
      (∀ x, x ≠ 7 → (run Q s detTape 16).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 16).core.regs 2 = ((s.core.regs 0 * s.core.regs 0) * (1 / 1000000 : ℝ)) ∧
      (run Q s detTape 16).core.regs 3 = (1 / 8 : ℝ) ∧
      (run Q s detTape 16).core.regs 4 = (s.core.regs 0 * (1 / 100 : ℝ)) ∧
      (run Q s detTape 16).core.regs 5 = (s.core.regs 0 * (1 / 200 : ℝ)) ∧
      (run Q s detTape 16).core.regs 6 = (1 : ℝ) ∧
      (run Q s detTape 16).core.regs 7 = ((Real.sqrt (2 : ℝ) * (5 : ℝ)) * (1 / 8 : ℝ)) ∧
      (∀ x, x ≠ 2 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → (run Q s detTape 16).core.regs x = s.core.regs x) ∧
      (run Q s detTape 16).core.mem = s.core.mem ∧
      (run Q s detTape 16).integerMemory = s.integerMemory ∧
      (run Q s detTape 16).work = s.work + 16 ∧
      cellsWritten Q s 16 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS0 rfl rfl rfl, cw_exec_at (i := 9) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS0 rfl rfl rfl, cw_exec_at (i := 13) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS0 rfl rfl rfl, cw_exec_at (i := 14) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS0 rfl rfl rfl, cw_exec_at (i := 15) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS0 rfl rfl rfl, cw_exec_at (i := 16) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS0 rfl rfl rfl, cw_exec_at (i := 17) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS0 rfl rfl rfl, cw_exec_at (i := 18) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS0 rfl rfl rfl, cw_exec_at (i := 19) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS0 rfl rfl rfl, cw_exec_at (i := 20) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS0 rfl rfl rfl, cw_exec_at (i := 21) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS0 rfl rfl rfl, cw_exec_at (i := 22) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS0 rfl rfl rfl, cw_exec_at (i := 23) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS0 rfl rfl rfl, cw_exec_at (i := 24) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS0 rfl rfl rfl, cw_exec_at (i := 25) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS0 rfl rfl rfl, cw_exec_at (i := 26) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS0 rfl rfl rfl, cw_exec_at (i := 27) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- `θ₀^ℓ > ε/200`: one more step. -/
lemma wl_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 28) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : ¬ (s.core.regs 6 - s.core.regs 5) ≤ 0) :
    (run Q s detTape 5).core.pc = 28 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 7 = s.core.ptrs 7 + 1 ∧
      (∀ x, x ≠ 7 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 6 = (s.core.regs 6 * s.core.regs 7) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 6 - s.core.regs 5) ∧
      (∀ x, x ≠ 6 → x ≠ 8 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 28) hS0 rfl rfl rfl, cw_exec_at (i := 28) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS0 rfl rfl rfl, cw_exec_at (i := 29) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS0 rfl rfl rfl, cw_exec_at (i := 30) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS0 rfl rfl rfl, cw_exec_at (i := 31) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 32) hS0 rfl rfl rfl, cw_exec_at (i := 32) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma wl_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 28) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : (s.core.regs 6 - s.core.regs 5) ≤ 0) :
    (run Q s detTape 4).core.pc = 35 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 8 = 1 ∧
      (run Q s detTape 4).core.ptrs 9 = 0 ∧
      (∀ x, x ≠ 8 → x ≠ 9 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs 8 = (s.core.regs 6 - s.core.regs 5) ∧
      (∀ x, x ≠ 8 → (run Q s detTape 4).core.regs x = s.core.regs x) ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 28) hS0 rfl rfl rfl, cw_exec_at (i := 28) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS0 rfl rfl rfl, cw_exec_at (i := 29) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS0 rfl rfl rfl, cw_exec_at (i := 33) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS0 rfl rfl rfl, cw_exec_at (i := 34) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma w16_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 35) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 7) :
    (run Q s detTape 7).core.pc = 35 ∧
      (run Q s detTape 7).halted = false ∧
      (run Q s detTape 7).core.ptrs 8 = 16 * s.core.ptrs 8 ∧
      (run Q s detTape 7).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (∀ x, x ≠ 8 → x ≠ 9 → (run Q s detTape 7).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 7).core.regs = s.core.regs ∧
      (run Q s detTape 7).core.mem = s.core.mem ∧
      (run Q s detTape 7).integerMemory = s.integerMemory ∧
      (run Q s detTape 7).work = s.work + 7 ∧
      cellsWritten Q s 7 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 35) hS0 rfl rfl rfl, cw_exec_at (i := 35) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS0 rfl rfl rfl, cw_exec_at (i := 36) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS0 rfl rfl rfl, cw_exec_at (i := 37) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS0 rfl rfl rfl, cw_exec_at (i := 38) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS0 rfl rfl rfl, cw_exec_at (i := 39) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS0 rfl rfl rfl, cw_exec_at (i := 40) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS0 rfl rfl rfl, cw_exec_at (i := 41) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma w16_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 35) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 7 ≤ s.core.ptrs 9) :
    (run Q s detTape 3).core.pc = 44 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 10 = 0 ∧
      (run Q s detTape 3).core.ptrs 11 = 1 ∧
      (∀ x, x ≠ 10 → x ≠ 11 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 35) hS0 rfl rfl rfl, cw_exec_at (i := 35) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS0 rfl rfl rfl, cw_exec_at (i := 42) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS0 rfl rfl rfl, cw_exec_at (i := 43) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma hh_inc (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 44) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 2 * s.core.ptrs 10 + 2 ≤ s.core.ptrs 6) :
    (run Q s detTape 7).core.pc = 44 ∧
      (run Q s detTape 7).halted = false ∧
      (run Q s detTape 7).core.ptrs 10 = s.core.ptrs 10 + 1 ∧
      (run Q s detTape 7).core.ptrs 11 = 2 * s.core.ptrs 11 ∧
      (run Q s detTape 7).core.ptrs 12 = 2 * s.core.ptrs 10 + 2 ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → (run Q s detTape 7).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 7).core.regs = s.core.regs ∧
      (run Q s detTape 7).core.mem = s.core.mem ∧
      (run Q s detTape 7).integerMemory = s.integerMemory ∧
      (run Q s detTape 7).work = s.work + 7 ∧
      cellsWritten Q s 7 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 44) hS0 rfl rfl rfl, cw_exec_at (i := 44) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS0 rfl rfl rfl, cw_exec_at (i := 45) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS0 rfl rfl rfl, cw_exec_at (i := 46) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS0 rfl rfl rfl, cw_exec_at (i := 47) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS0 rfl rfl rfl, cw_exec_at (i := 49) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS0 rfl rfl rfl, cw_exec_at (i := 50) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS0 rfl rfl rfl, cw_exec_at (i := 51) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `h = ⌊k/2⌋`, `s = k - 2h + 1`; start the row table. -/
lemma hh_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 44) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 6 < 2 * s.core.ptrs 10 + 2) :
    (run Q s detTape 13).core.pc = 60 ∧
      (run Q s detTape 13).halted = false ∧
      (run Q s detTape 13).core.ptrs 9 = 0 ∧
      (run Q s detTape 13).core.ptrs 12 = 2 * s.core.ptrs 10 ∧
      (run Q s detTape 13).core.ptrs 13 = s.core.ptrs 6 - 2 * s.core.ptrs 10 + 1 ∧
      (run Q s detTape 13).core.ptrs 14 = s.core.ptrs 3 + 64 ∧
      (run Q s detTape 13).core.ptrs 15 = 64 ∧
      (run Q s detTape 13).core.ptrs 16 = 1 ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → (run Q s detTape 13).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 13).core.regs = s.core.regs ∧
      (run Q s detTape 13).core.mem = s.core.mem ∧
      (run Q s detTape 13).integerMemory = s.integerMemory ∧
      (run Q s detTape 13).work = s.work + 13 ∧
      cellsWritten Q s 13 = ∅ := by
  have hS0 := emb_trans hE (emb_opre0 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 44) hS0 rfl rfl rfl, cw_exec_at (i := 44) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS0 rfl rfl rfl, cw_exec_at (i := 45) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS0 rfl rfl rfl, cw_exec_at (i := 46) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS0 rfl rfl rfl, cw_exec_at (i := 47) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS0 rfl rfl rfl, cw_exec_at (i := 48) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS0 rfl rfl rfl, cw_exec_at (i := 52) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS0 rfl rfl rfl, cw_exec_at (i := 53) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS0 rfl rfl rfl, cw_exec_at (i := 54) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS0 rfl rfl rfl, cw_exec_at (i := 55) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS0 rfl rfl rfl, cw_exec_at (i := 56) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS0 rfl rfl rfl, cw_exec_at (i := 57) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS0 rfl rfl rfl, cw_exec_at (i := 58) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS0 rfl rfl rfl, cw_exec_at (i := 59) hS0 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma rb_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 60) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 3) :
    (run Q s detTape 6).core.pc = 60 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 6).core.ptrs 12 = s.core.ptrs 15 + s.core.ptrs 9 ∧
      (run Q s detTape 6).core.ptrs 16 = s.core.ptrs 16 + s.core.ptrs 4 ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 16 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory (s.core.ptrs 15 + s.core.ptrs 9) = s.core.ptrs 16 ∧
      (∀ z, z ≠ s.core.ptrs 15 + s.core.ptrs 9 → (run Q s detTape 6).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      ∀ c ∈ cellsWritten Q s 6, c = (false, s.core.ptrs 15 + s.core.ptrs 9) := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 0) hS60 rfl rfl rfl, cw_exec_at (i := 0) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS60 rfl rfl rfl, cw_exec_at (i := 1) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS60 rfl rfl rfl, cw_exec_at (i := 2) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS60 rfl rfl rfl, cw_exec_at (i := 3) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS60 rfl rfl rfl, cw_exec_at (i := 4) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS60 rfl rfl rfl, cw_exec_at (i := 5) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma rb_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 60) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 3 ≤ s.core.ptrs 9) :
    (run Q s detTape 8).core.pc = 73 ∧
      (run Q s detTape 8).halted = false ∧
      (run Q s detTape 8).core.ptrs 12 = 0 ∧
      (run Q s detTape 8).core.ptrs 14 = s.core.ptrs 14 + 2 * s.core.ptrs 11 ∧
      (run Q s detTape 8).core.ptrs 16 = 0 ∧
      (run Q s detTape 8).core.ptrs 17 = s.core.ptrs 14 ∧
      (run Q s detTape 8).core.ptrs 18 = s.core.ptrs 14 + s.core.ptrs 11 ∧
      (run Q s detTape 8).core.ptrs 19 = 0 ∧
      (∀ x, x ≠ 12 → x ≠ 14 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → (run Q s detTape 8).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 8).core.regs = s.core.regs ∧
      (run Q s detTape 8).core.mem = s.core.mem ∧
      (run Q s detTape 8).integerMemory = s.integerMemory ∧
      (run Q s detTape 8).work = s.work + 8 ∧
      cellsWritten Q s 8 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 0) hS60 rfl rfl rfl, cw_exec_at (i := 0) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS60 rfl rfl rfl, cw_exec_at (i := 6) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS60 rfl rfl rfl, cw_exec_at (i := 7) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS60 rfl rfl rfl, cw_exec_at (i := 8) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 9) hS60 rfl rfl rfl, cw_exec_at (i := 9) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS60 rfl rfl rfl, cw_exec_at (i := 10) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS60 rfl rfl rfl, cw_exec_at (i := 11) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS60 rfl rfl rfl, cw_exec_at (i := 12) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma xt_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 73) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 19 < s.core.ptrs 11)
    (hx0 : s.core.ptrs 17 < s.core.ptrs 18) :
    (run Q s detTape 6).core.pc = 79 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 9 = 0 ∧
      (run Q s detTape 6).core.ptrs 20 = s.core.ptrs 18 + s.core.ptrs 19 ∧
      (∀ x, x ≠ 9 → x ≠ 20 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory (s.core.ptrs 17 + s.core.ptrs 19) = s.core.ptrs 16 ∧
      (run Q s detTape 6).integerMemory (s.core.ptrs 18 + s.core.ptrs 19) = s.core.ptrs 12 ∧
      (∀ z, z ≠ s.core.ptrs 17 + s.core.ptrs 19 → z ≠ s.core.ptrs 18 + s.core.ptrs 19 → (run Q s detTape 6).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      ∀ c ∈ cellsWritten Q s 6, c = (false, s.core.ptrs 17 + s.core.ptrs 19) ∨ c = (false, s.core.ptrs 18 + s.core.ptrs 19) := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 hx0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 13) hS60 rfl rfl rfl, cw_exec_at (i := 13) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS60 rfl rfl rfl, cw_exec_at (i := 14) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS60 rfl rfl rfl, cw_exec_at (i := 15) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS60 rfl rfl rfl, cw_exec_at (i := 16) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS60 rfl rfl rfl, cw_exec_at (i := 17) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS60 rfl rfl rfl, cw_exec_at (i := 18) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

lemma xs_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 79) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 11) :
    (run Q s detTape 4).core.pc = 79 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 16 = s.core.ptrs 16 + s.core.ptrs 13 ∧
      (∀ x, x ≠ 9 → x ≠ 16 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 19) hS60 rfl rfl rfl, cw_exec_at (i := 19) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS60 rfl rfl rfl, cw_exec_at (i := 20) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS60 rfl rfl rfl, cw_exec_at (i := 21) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS60 rfl rfl rfl, cw_exec_at (i := 22) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma xs_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 79) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 9) :
    (run Q s detTape 4).core.pc = 73 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 12 = s.core.ptrs 12 + s.core.ptrs 13 ∧
      (run Q s detTape 4).core.ptrs 19 = s.core.ptrs 19 + 1 ∧
      (∀ x, x ≠ 12 → x ≠ 19 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 19) hS60 rfl rfl rfl, cw_exec_at (i := 19) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS60 rfl rfl rfl, cw_exec_at (i := 23) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS60 rfl rfl rfl, cw_exec_at (i := 24) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS60 rfl rfl rfl, cw_exec_at (i := 25) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma xt_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 73) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 19) :
    (run Q s detTape 4).core.pc = 89 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = 0 ∧
      (run Q s detTape 4).core.ptrs 20 = 16 ∧
      (run Q s detTape 4).core.ptrs 21 = s.core.ptrs 14 ∧
      (∀ x, x ≠ 9 → x ≠ 20 → x ≠ 21 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 13) hS60 rfl rfl rfl, cw_exec_at (i := 13) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS60 rfl rfl rfl, cw_exec_at (i := 26) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS60 rfl rfl rfl, cw_exec_at (i := 27) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS60 rfl rfl rfl, cw_exec_at (i := 28) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma nbs_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 89) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 5) :
    (run Q s detTape 4).core.pc = 89 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 14 = s.core.ptrs 14 + s.core.ptrs 20 ∧
      (∀ x, x ≠ 9 → x ≠ 14 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS60 rfl rfl rfl, cw_exec_at (i := 29) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS60 rfl rfl rfl, cw_exec_at (i := 30) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS60 rfl rfl rfl, cw_exec_at (i := 31) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 32) hS60 rfl rfl rfl, cw_exec_at (i := 32) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma nbs_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 89) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 9) :
    (run Q s detTape 6).core.pc = 98 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 14 = s.core.ptrs 14 + s.core.ptrs 5 ∧
      (run Q s detTape 6).core.ptrs 19 = 0 ∧
      (run Q s detTape 6).core.ptrs 22 = s.core.ptrs 14 ∧
      (run Q s detTape 6).core.ptrs 23 = 0 ∧
      (run Q s detTape 6).core.ptrs 24 = s.core.ptrs 21 ∧
      (∀ x, x ≠ 14 → x ≠ 19 → x ≠ 22 → x ≠ 23 → x ≠ 24 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS60 rfl rfl rfl, cw_exec_at (i := 29) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS60 rfl rfl rfl, cw_exec_at (i := 33) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS60 rfl rfl rfl, cw_exec_at (i := 34) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS60 rfl rfl rfl, cw_exec_at (i := 35) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS60 rfl rfl rfl, cw_exec_at (i := 36) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS60 rfl rfl rfl, cw_exec_at (i := 37) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma vx_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 98) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 19 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 100 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 25 = 0 ∧
      (∀ x, x ≠ 25 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 38) hS60 rfl rfl rfl, cw_exec_at (i := 38) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS60 rfl rfl rfl, cw_exec_at (i := 39) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Neighbour table done; start the walks. -/
lemma vx_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 98) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 19) :
    (run Q s detTape 6).core.pc = 365 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 14 = s.core.ptrs 14 + s.core.ptrs 7 ∧
      (run Q s detTape 6).core.ptrs 23 = 0 ∧
      (run Q s detTape 6).core.ptrs 35 = s.core.ptrs 14 ∧
      (run Q s detTape 6).core.ptrs 36 = s.core.ptrs 14 + s.core.ptrs 7 ∧
      (run Q s detTape 6).core.ptrs 37 = s.core.ptrs 14 + s.core.ptrs 7 ∧
      (∀ x, x ≠ 14 → x ≠ 23 → x ≠ 35 → x ≠ 36 → x ≠ 37 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 38) hS60 rfl rfl rfl, cw_exec_at (i := 38) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS360 rfl rfl rfl, cw_exec_at (i := 0) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS360 rfl rfl rfl, cw_exec_at (i := 1) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS360 rfl rfl rfl, cw_exec_at (i := 2) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS360 rfl rfl rfl, cw_exec_at (i := 3) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS360 rfl rfl rfl, cw_exec_at (i := 4) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma vy_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 100) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 25 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 102 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 26 = 0 ∧
      (∀ x, x ≠ 26 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 40) hS60 rfl rfl rfl, cw_exec_at (i := 40) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS60 rfl rfl rfl, cw_exec_at (i := 41) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma vy_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 100) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 25) :
    (run Q s detTape 3).core.pc = 98 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 19 = s.core.ptrs 19 + 1 ∧
      (∀ x, x ≠ 19 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  have hS300 := emb_trans hE (emb_opre5 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 40) hS60 rfl rfl rfl, cw_exec_at (i := 40) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS300 rfl rfl rfl, cw_exec_at (i := 58) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS300 rfl rfl rfl, cw_exec_at (i := 59) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma vb_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 102) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 13 ≤ s.core.ptrs 26) :
    (run Q s detTape 3).core.pc = 100 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 25 = s.core.ptrs 25 + 1 ∧
      (∀ x, x ≠ 25 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  have hS300 := emb_trans hE (emb_opre5 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 42) hS60 rfl rfl rfl, cw_exec_at (i := 42) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS300 rfl rfl rfl, cw_exec_at (i := 56) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS300 rfl rfl rfl, cw_exec_at (i := 57) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma wv_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 365) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 23 < s.core.ptrs 5) :
    (run Q s detTape 2).core.pc = 367 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 9 = 0 ∧
      (∀ x, x ≠ 9 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 5) hS360 rfl rfl rfl, cw_exec_at (i := 5) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS360 rfl rfl rfl, cw_exec_at (i := 6) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Walk table done; the multiples table base; `E := 1`. -/
lemma wv_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 365) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 23) :
    (run Q s detTape 6).core.pc = 408 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 9 = 0 ∧
      (run Q s detTape 6).core.ptrs 14 = s.core.ptrs 37 + s.core.ptrs 5 ∧
      (run Q s detTape 6).core.ptrs 40 = s.core.ptrs 37 ∧
      (run Q s detTape 6).core.ptrs 41 = 1 ∧
      (∀ x, x ≠ 9 → x ≠ 14 → x ≠ 40 → x ≠ 41 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 5) hS360 rfl rfl rfl, cw_exec_at (i := 5) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS360 rfl rfl rfl, cw_exec_at (i := 43) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS360 rfl rfl rfl, cw_exec_at (i := 44) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS360 rfl rfl rfl, cw_exec_at (i := 45) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS360 rfl rfl rfl, cw_exec_at (i := 46) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS360 rfl rfl rfl, cw_exec_at (i := 47) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma wz_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 367) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 7) :
    (run Q s detTape 5).core.pc = 367 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 5).core.ptrs 20 = s.core.ptrs 35 + s.core.ptrs 9 ∧
      (∀ x, x ≠ 9 → x ≠ 20 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs = s.core.regs ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = 0 ∧
      (∀ z, z ≠ s.core.ptrs 35 + s.core.ptrs 9 → (run Q s detTape 5).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      ∀ c ∈ cellsWritten Q s 5, c = (false, s.core.ptrs 35 + s.core.ptrs 9) := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 7) hS360 rfl rfl rfl, cw_exec_at (i := 7) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS360 rfl rfl rfl, cw_exec_at (i := 8) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 9) hS360 rfl rfl rfl, cw_exec_at (i := 9) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS360 rfl rfl rfl, cw_exec_at (i := 10) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS360 rfl rfl rfl, cw_exec_at (i := 11) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma wz_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 367) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 7 ≤ s.core.ptrs 9) :
    (run Q s detTape 2).core.pc = 373 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 38 = 0 ∧
      (∀ x, x ≠ 38 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 7) hS360 rfl rfl rfl, cw_exec_at (i := 7) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS360 rfl rfl rfl, cw_exec_at (i := 12) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma ww_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 373) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 8 ≤ s.core.ptrs 38) :
    (run Q s detTape 3).core.pc = 365 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (∀ x, x ≠ 23 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 13) hS360 rfl rfl rfl, cw_exec_at (i := 13) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS360 rfl rfl rfl, cw_exec_at (i := 41) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS360 rfl rfl rfl, cw_exec_at (i := 42) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma ww_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 373) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 8) :
    (run Q s detTape 3).core.pc = 376 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 9 = 0 ∧
      (run Q s detTape 3).core.ptrs 39 = s.core.ptrs 23 ∧
      (∀ x, x ≠ 9 → x ≠ 39 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 13) hS360 rfl rfl rfl, cw_exec_at (i := 13) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS360 rfl rfl rfl, cw_exec_at (i := 14) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS360 rfl rfl rfl, cw_exec_at (i := 15) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- One step of the walk: `cur := nb[cur][digit i]`. -/
lemma ws_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (gv av uv : ℤ) (s : State)
    (hpc : s.core.pc = 376) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = gv)
    (fi1 : s.integerMemory (s.core.ptrs 22 + s.core.ptrs 39) = av)
    (fi2 : s.integerMemory (av + gv) = uv)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 7) :
    (run Q s detTape 9).core.pc = 376 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 9).core.ptrs 20 = av + gv ∧
      (run Q s detTape 9).core.ptrs 33 = gv ∧
      (run Q s detTape 9).core.ptrs 34 = av ∧
      (run Q s detTape 9).core.ptrs 39 = uv ∧
      (∀ x, x ≠ 9 → x ≠ 20 → x ≠ 33 → x ≠ 34 → x ≠ 39 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs = s.core.regs ∧
      (run Q s detTape 9).core.mem = s.core.mem ∧
      (run Q s detTape 9).integerMemory = s.integerMemory ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      cellsWritten Q s 9 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 fi2 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 35 + ptrs 9 → im z = gv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 22 + ptrs 39 → im z = av := fun z hz => hz ▸ fi1
  have ei2 : ∀ z, z = av + gv → im z = uv := fun z hz => hz ▸ fi2
  rw [hpc]
  rw [run_exec_at (i := 16) hS360 rfl rfl rfl, cw_exec_at (i := 16) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS360 rfl rfl rfl, cw_exec_at (i := 17) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS360 rfl rfl rfl, cw_exec_at (i := 18) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2]
  rw [run_exec_at (i := 19) hS360 rfl rfl rfl, cw_exec_at (i := 19) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS360 rfl rfl rfl, cw_exec_at (i := 20) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2]
  rw [run_exec_at (i := 21) hS360 rfl rfl rfl, cw_exec_at (i := 21) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS360 rfl rfl rfl, cw_exec_at (i := 22) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1, ei2]
  rw [run_exec_at (i := 23) hS360 rfl rfl rfl, cw_exec_at (i := 23) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS360 rfl rfl rfl, cw_exec_at (i := 24) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Store the walk end. -/
lemma ws_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 376) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 7 ≤ s.core.ptrs 9) :
    (run Q s detTape 5).core.pc = 389 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 9 = 0 ∧
      (run Q s detTape 5).core.ptrs 37 = s.core.ptrs 37 + 1 ∧
      (run Q s detTape 5).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 9 → x ≠ 37 → x ≠ 38 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs = s.core.regs ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory (s.core.ptrs 37) = s.core.ptrs 39 ∧
      (∀ z, z ≠ s.core.ptrs 37 → (run Q s detTape 5).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      ∀ c ∈ cellsWritten Q s 5, c = (false, s.core.ptrs 37) := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 16) hS360 rfl rfl rfl, cw_exec_at (i := 16) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS360 rfl rfl rfl, cw_exec_at (i := 25) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS360 rfl rfl rfl, cw_exec_at (i := 26) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS360 rfl rfl rfl, cw_exec_at (i := 27) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS360 rfl rfl rfl, cw_exec_at (i := 28) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma wi_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 389) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 7 ≤ s.core.ptrs 9) :
    (run Q s detTape 2).core.pc = 373 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS360 rfl rfl rfl, cw_exec_at (i := 29) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS360 rfl rfl rfl, cw_exec_at (i := 40) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

/-- Digit `i` was 15: reset it, carry. -/
lemma wi_carry (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (gv : ℤ) (s : State)
    (hpc : s.core.pc = 389) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = gv)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 7)
    (hb1 : 16 ≤ gv + 1) :
    (run Q s detTape 9).core.pc = 389 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 9).core.ptrs 20 = s.core.ptrs 35 + s.core.ptrs 9 ∧
      (run Q s detTape 9).core.ptrs 33 = gv + 1 ∧
      (run Q s detTape 9).core.ptrs 34 = 16 ∧
      (∀ x, x ≠ 9 → x ≠ 20 → x ≠ 33 → x ≠ 34 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs = s.core.regs ∧
      (run Q s detTape 9).core.mem = s.core.mem ∧
      (run Q s detTape 9).integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = 0 ∧
      (∀ z, z ≠ s.core.ptrs 35 + s.core.ptrs 9 → (run Q s detTape 9).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      ∀ c ∈ cellsWritten Q s 9, c = (false, s.core.ptrs 35 + s.core.ptrs 9) := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 35 + ptrs 9 → im z = gv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 29) hS360 rfl rfl rfl, cw_exec_at (i := 29) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS360 rfl rfl rfl, cw_exec_at (i := 30) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS360 rfl rfl rfl, cw_exec_at (i := 31) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 32) hS360 rfl rfl rfl, cw_exec_at (i := 32) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS360 rfl rfl rfl, cw_exec_at (i := 33) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS360 rfl rfl rfl, cw_exec_at (i := 34) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS360 rfl rfl rfl, cw_exec_at (i := 37) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS360 rfl rfl rfl, cw_exec_at (i := 38) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS360 rfl rfl rfl, cw_exec_at (i := 39) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- Increment digit `i`. -/
lemma wi_nocarry (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (gv : ℤ) (s : State)
    (hpc : s.core.pc = 389) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = gv)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 7)
    (hb1 : gv + 1 < 16) :
    (run Q s detTape 9).core.pc = 373 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 20 = s.core.ptrs 35 + s.core.ptrs 9 ∧
      (run Q s detTape 9).core.ptrs 33 = gv + 1 ∧
      (run Q s detTape 9).core.ptrs 34 = 16 ∧
      (∀ x, x ≠ 20 → x ≠ 33 → x ≠ 34 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs = s.core.regs ∧
      (run Q s detTape 9).core.mem = s.core.mem ∧
      (run Q s detTape 9).integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = gv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 35 + s.core.ptrs 9 → (run Q s detTape 9).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      ∀ c ∈ cellsWritten Q s 9, c = (false, s.core.ptrs 35 + s.core.ptrs 9) := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 35 + ptrs 9 → im z = gv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 29) hS360 rfl rfl rfl, cw_exec_at (i := 29) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS360 rfl rfl rfl, cw_exec_at (i := 30) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS360 rfl rfl rfl, cw_exec_at (i := 31) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 32) hS360 rfl rfl rfl, cw_exec_at (i := 32) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS360 rfl rfl rfl, cw_exec_at (i := 33) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS360 rfl rfl rfl, cw_exec_at (i := 34) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS360 rfl rfl rfl, cw_exec_at (i := 35) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS360 rfl rfl rfl, cw_exec_at (i := 36) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS360 rfl rfl rfl, cw_exec_at (i := 40) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

end DetANN.Thm11

-- ===== T11_Math =====
namespace DetANN.Thm11

open Finset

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

-- ===== T11_PreA1 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- `d' := 2 d'` while `d' < d`: ends with `d' = 2^clog₂ d`. -/
lemma pad_loop (d : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h4 : s₀.core.ptrs 4 = d) :
    ∀ k t s, t + k = Nat.clog 2 d → s.core.ptrs 5 = 2 ^ t → s.core.ptrs 6 = (t : ℤ) →
      F11 {5, 6} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 9 → s.halted = false →
      ∃ u, u ≤ k * 4 ∧ (run Q s detTape u).core.pc = 9 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 5 = 2 ^ Nat.clog 2 d ∧ (run Q s detTape u).core.ptrs 6 = Nat.clog 2 d ∧
          F11 {5, 6} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk h5 h6 hF hpc hh
  refine loop11 (Q := Q) (H := 9) (fun t s => s.core.ptrs 5 = 2 ^ t ∧ s.core.ptrs 6 = (t : ℤ) ∧
      F11 {5, 6} ∅ (fun _ => False) (fun _ => False) s₀ s) (Nat.clog 2 d) 4 ?_ k t s hk ⟨h5, h6, hF⟩ hpc hh
  intro t s ht ⟨i5, i6, iF⟩ hpc hh
  have e4 : s.core.ptrs 4 = d := by rw [iF.1 4 (by decide), h4]
  have hlt : 2 ^ t < d := Nat.pow_lt_of_lt_clog ht
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ :=
    pad_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i5, e4]; exact_mod_cast hlt)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i5]; ring, by rw [g4, i6]; push_cast; ring, ?_⟩
  refine f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

/-- `t := t θ` while `t > ε/200`: ends with `ℓ = walkLen ε`. -/
lemma wl_loop (ε : ℝ) (hε : 0 < ε) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h5 : s₀.core.regs 5 = ε * (1 / 200)) (h7 : s₀.core.regs 7 = theta0) :
    ∀ k t s, t + k = walkLen ε → s.core.ptrs 7 = (t : ℤ) → s.core.regs 6 = theta0 ^ t →
      F11 {7} {6, 8} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 28 → s.halted = false →
      ∃ u, u ≤ k * 5 ∧ (run Q s detTape u).core.pc = 28 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 7 = walkLen ε ∧ (run Q s detTape u).core.regs 6 = theta0 ^ walkLen ε ∧
          F11 {7} {6, 8} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk i7 i6 iF hpc hh
  refine loop11 (Q := Q) (H := 28) (fun t s => s.core.ptrs 7 = (t : ℤ) ∧ s.core.regs 6 = theta0 ^ t ∧
      F11 {7} {6, 8} (fun _ => False) (fun _ => False) s₀ s) (walkLen ε) 5 ?_ k t s hk ⟨i7, i6, iF⟩ hpc hh
  intro t s ht ⟨i7, i6, iF⟩ hpc hh
  have hno : ¬ theta0 ^ t ≤ ε / 200 := fun h => absurd ((walkLen_le_iff ε hε t).2 h) (by omega)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ :=
    wl_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2])
      (by rw [i6, iF.2.1 5 (by decide), h5]; intro h; exact hno (by linarith))
  refine ⟨5, le_rfl, g1, g2, g10, by rw [g3, i7]; push_cast; ring, ?_, ?_⟩
  · rw [g5, i6, iF.2.1 7 (by decide), h7]; ring
  · refine f11_trans iF ⟨fun y hy => g4 y (by rintro rfl; simp at hy), fun y hy => g7 y
      (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), fun z _ => by rw [g8], fun z _ => by rw [g9]⟩

/-- `W := 16 W`, `ℓ` times. -/
lemma w16_loop (ℓ : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ) :
    ∀ k t s, t + k = ℓ → s.core.ptrs 9 = (t : ℤ) → s.core.ptrs 8 = 16 ^ t →
      F11 {8, 9} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 35 → s.halted = false →
      ∃ u, u ≤ k * 7 ∧ (run Q s detTape u).core.pc = 35 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = ℓ ∧ (run Q s detTape u).core.ptrs 8 = 16 ^ ℓ ∧
          F11 {8, 9} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk i9 i8 iF hpc hh
  refine loop11 (Q := Q) (H := 35) (fun t s => s.core.ptrs 9 = (t : ℤ) ∧ s.core.ptrs 8 = 16 ^ t ∧
      F11 {8, 9} ∅ (fun _ => False) (fun _ => False) s₀ s) ℓ 7 ?_ k t s hk ⟨i9, i8, iF⟩ hpc hh
  intro t s ht ⟨i9, i8, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ :=
    w16_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i9, iF.1 7 (by decide), h7]; exact_mod_cast ht)
  refine ⟨7, le_rfl, g1, g2, g9, by rw [g4, i9]; push_cast; ring, by rw [g3, i8]; ring, ?_⟩
  refine f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

/-- `h := h + 1`, `m₂ := 2 m₂` while `2h + 2 ≤ k`: ends with `h = ⌊k/2⌋`. -/
lemma hh_loop (kk : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h6 : s₀.core.ptrs 6 = kk) :
    ∀ k t s, t + k = kk / 2 → s.core.ptrs 10 = (t : ℤ) → s.core.ptrs 11 = 2 ^ t →
      F11 {10, 11, 12} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 44 → s.halted = false →
      ∃ u, u ≤ k * 7 ∧ (run Q s detTape u).core.pc = 44 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 10 = (kk / 2 : ℕ) ∧ (run Q s detTape u).core.ptrs 11 = 2 ^ (kk / 2) ∧
          F11 {10, 11, 12} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk i10 i11 iF hpc hh
  refine loop11 (Q := Q) (H := 44) (fun t s => s.core.ptrs 10 = (t : ℤ) ∧ s.core.ptrs 11 = 2 ^ t ∧
      F11 {10, 11, 12} ∅ (fun _ => False) (fun _ => False) s₀ s) (kk / 2) 7 ?_ k t s hk ⟨i10, i11, iF⟩ hpc hh
  intro t s ht ⟨i10, i11, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, _, g6, g7, g8, g9, g10, _⟩ :=
    hh_inc Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i10, iF.1 6 (by decide), h6]; omega)
  refine ⟨7, le_rfl, g1, g2, g10, by rw [g3, i10]; push_cast; ring, by rw [g4, i11]; ring, ?_⟩
  refine f11_trans iF ⟨fun y hy => g6 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
    (by rintro rfl; simp at hy), fun y _ => by rw [g7], fun z _ => by rw [g8], fun z _ => by rw [g9]⟩

omit hE in
lemma theta0_eq : theta0 = Real.sqrt (2 : ℝ) * (5 : ℝ) * (1 / 8 : ℝ) := by unfold theta0; ring

/-- **Phase A1.** From a start state with `n > 1`, `d`, `ε` in its input cells, to instruction 60. -/
lemma phaseA1 (n d : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (s : State) (hpc : s.core.pc = 0)
    (hh : s.halted = false) (hp0 : s.core.ptrs 0 = 0) (hi0 : s.integerMemory 0 = n)
    (hi1 : s.integerMemory 1 = d) (hm0 : s.core.mem 0 = ε) :
    ∃ u, u ≤ 60 + 11 * Nat.clog 2 d + 12 * walkLen ε ∧
      (run Q s detTape u).core.pc = 60 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 0 = 0 ∧ (run Q s detTape u).core.ptrs 1 = 1 ∧
      (run Q s detTape u).core.ptrs 2 = 2 ∧ (run Q s detTape u).core.ptrs 3 = n ∧
      (run Q s detTape u).core.ptrs 4 = d ∧ (run Q s detTape u).core.ptrs 5 = 2 ^ Nat.clog 2 d ∧
      (run Q s detTape u).core.ptrs 6 = Nat.clog 2 d ∧ (run Q s detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q s detTape u).core.ptrs 8 = 16 ^ walkLen ε ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 10 = (Nat.clog 2 d / 2 : ℕ) ∧
      (run Q s detTape u).core.ptrs 11 = 2 ^ (Nat.clog 2 d / 2) ∧
      (run Q s detTape u).core.ptrs 13 = (Nat.clog 2 d % 2 + 1 : ℕ) ∧
      (run Q s detTape u).core.ptrs 14 = n + 64 ∧ (run Q s detTape u).core.ptrs 15 = 64 ∧
      (run Q s detTape u).core.ptrs 16 = 1 ∧
      (run Q s detTape u).core.regs 0 = ε ∧ (run Q s detTape u).core.regs 1 = 0 ∧
      (run Q s detTape u).core.regs 2 = ε * ε * (1 / 1000000) ∧
      (run Q s detTape u).core.regs 4 = ε * (1 / 100) ∧
      F11 (Finset.Icc 1 16) (Finset.range 9) (fun _ => False) (fun _ => False) s (run Q s detTape u) := by
  set kk := Nat.clog 2 d
  set ℓ := walkLen ε
  -- prologue
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, _⟩ :=
    op_init Q c0 Cb K Cp X3 hE n d ε s hpc hh hp0 hi0 hi1 hm0 (by exact_mod_cast hn)
  set s1 := run Q s detTape 9 with hs1
  have q0 : s1.core.ptrs 0 = 0 := by rw [a9 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0]
  -- pad loop
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ := pad_loop Q c0 Cb K Cp X3 hE d s1 q0 a3 a4 a6 kk 0 s1 (by omega)
    (by rw [a7]; norm_num) a8 (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ≠ 5 → y ≠ 6 → s2.core.ptrs y = s1.core.ptrs y := fun y e5 e6 =>
    bF.1 y (by simp [e5, e6])
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, _⟩ :=
    pad_exit Q c0 Cb K Cp X3 hE s2 b1 b2 (by rw [p2 0 (by decide) (by decide), q0])
      (by rw [p2 1 (by decide) (by decide), a3]) (by rw [p2 2 (by decide) (by decide), a4])
      (by rw [p2 4 (by decide) (by decide), a6, b4]; exact_mod_cast Nat.le_pow_clog (by norm_num) d)
  set s3 := run Q s2 detTape 16 with hs3
  have r2 : s2.core.regs = s1.core.regs := funext fun y => bF.2.1 y (by simp)
  have p3 : ∀ y, y ≠ 7 → s3.core.ptrs y = s1.core.ptrs y ∨ y = 5 ∨ y = 6 := by
    intro y e7
    by_cases e5 : y = 5
    · exact Or.inr (Or.inl e5)
    by_cases e6 : y = 6
    · exact Or.inr (Or.inr e6)
    exact Or.inl (by rw [c4 y e7, p2 y e5 e6])
  have q30 : s3.core.ptrs 0 = 0 := by rcases p3 0 (by decide) with h | h | h <;> [rw [h, q0]; omega; omega]
  have q31 : s3.core.ptrs 1 = 1 := by rcases p3 1 (by decide) with h | h | h <;> [rw [h, a3]; omega; omega]
  have q32 : s3.core.ptrs 2 = 2 := by rcases p3 2 (by decide) with h | h | h <;> [rw [h, a4]; omega; omega]
  -- walk length
  obtain ⟨u4, hu4, d1, d2, d3, d4, d5, dF⟩ := wl_loop Q c0 Cb K Cp X3 hE ε hε s3 q30 q31 q32
    (by rw [c8, r2, a10]) (by rw [c10, theta0_eq]) ℓ 0 s3 (by omega) c3 (by rw [c9]; simp)
    (f11_refl _ _ _ _ _) c1 c2
  set s4 := run Q s3 detTape u4 with hs4
  have p4 : ∀ y, y ≠ 7 → s4.core.ptrs y = s3.core.ptrs y := fun y e => dF.1 y (by simp [e])
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ :=
    wl_exit Q c0 Cb K Cp X3 hE s4 d1 d2 (by rw [p4 0 (by decide), q30]) (by rw [p4 1 (by decide), q31])
      (by rw [p4 2 (by decide), q32])
      (by rw [d5, dF.2.1 5 (by decide), c8, r2, a10]
          have := (walkLen_le_iff ε hε ℓ).1 le_rfl; linarith)
  set s5 := run Q s4 detTape 4 with hs5
  have p5 : ∀ y, y ≠ 8 → y ≠ 9 → s5.core.ptrs y = s4.core.ptrs y := e5
  -- 16^ℓ
  obtain ⟨u6, hu6, f1, f2, f3, f4, f5, fF⟩ := w16_loop Q c0 Cb K Cp X3 hE ℓ s5
    (by rw [p5 0 (by decide) (by decide), p4 0 (by decide), q30])
    (by rw [p5 1 (by decide) (by decide), p4 1 (by decide), q31])
    (by rw [p5 2 (by decide) (by decide), p4 2 (by decide), q32])
    (by rw [p5 7 (by decide) (by decide), d4]) ℓ 0 s5 (by omega) e4 (by rw [e3]; norm_num)
    (f11_refl _ _ _ _ _) e1 e2
  set s6 := run Q s5 detTape u6 with hs6
  have p6 : ∀ y, y ≠ 8 → y ≠ 9 → s6.core.ptrs y = s5.core.ptrs y := fun y a b => fF.1 y (by simp [a, b])
  have q60 : s6.core.ptrs 0 = 0 := by
    rw [p6 0 (by decide) (by decide), p5 0 (by decide) (by decide), p4 0 (by decide), q30]
  have q61 : s6.core.ptrs 1 = 1 := by
    rw [p6 1 (by decide) (by decide), p5 1 (by decide) (by decide), p4 1 (by decide), q31]
  have q62 : s6.core.ptrs 2 = 2 := by
    rw [p6 2 (by decide) (by decide), p5 2 (by decide) (by decide), p4 2 (by decide), q32]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ :=
    w16_exit Q c0 Cb K Cp X3 hE s6 f1 f2 q60 q61 q62
      (by rw [f4, p6 7 (by decide) (by decide), p5 7 (by decide) (by decide), d4])
  set s7 := run Q s6 detTape 3 with hs7
  have e6' : s6.core.ptrs 6 = kk := by
    rw [p6 6 (by decide) (by decide), p5 6 (by decide) (by decide), p4 6 (by decide)]
    rcases p3 6 (by decide) with h | h | h
    · rw [c4 6 (by decide), b5]
    · omega
    · rw [c4 6 (by decide), b5]
  have p7 : ∀ y, y ≠ 10 → y ≠ 11 → s7.core.ptrs y = s6.core.ptrs y := g5
  -- h = ⌊k/2⌋
  obtain ⟨u8, hu8, h1, h2, h3, h4, h5, hF⟩ := hh_loop Q c0 Cb K Cp X3 hE kk s7
    (by rw [p7 0 (by decide) (by decide), q60]) (by rw [p7 1 (by decide) (by decide), q61])
    (by rw [p7 2 (by decide) (by decide), q62]) (by rw [p7 6 (by decide) (by decide), e6'])
    (kk / 2) 0 s7 (by omega) g3 (by rw [g4]; norm_num) (f11_refl _ _ _ _ _) g1 g2
  set s8 := run Q s7 detTape u8 with hs8
  have p8 : ∀ y, y ≠ 10 → y ≠ 11 → y ≠ 12 → s8.core.ptrs y = s7.core.ptrs y := fun y a b c =>
    hF.1 y (by simp [a, b, c])
  -- the chain of frames for the pointers that are not touched after the prologue
  have P18 : ∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 →
      s8.core.ptrs y = s1.core.ptrs y := by
    intro y y5 y6 y7 y8 y9 y10 y11 y12
    rw [p8 y y10 y11 y12, p7 y y10 y11, p6 y y8 y9, p5 y y8 y9, p4 y y7, c4 y y7, p2 y y5 y6]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, _⟩ :=
    hh_exit Q c0 Cb K Cp X3 hE s8 h1 h2
      (by rw [P18 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q0])
      (by rw [P18 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a3])
      (by rw [P18 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a4])
      (by rw [h4, p8 6 (by decide) (by decide) (by decide), p7 6 (by decide) (by decide), e6']; omega)
  set s9 := run Q s8 detTape 13 with hs9
  have hrun : run Q s detTape (9 + u2 + 16 + u4 + 4 + u6 + 3 + u8 + 13) = s9 := by
    simp only [run_add]; rfl
  have Q9 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → s9.core.ptrs y = s8.core.ptrs y := k9
  have R9' : s9.core.regs = s5.core.regs := by
    rw [k10, show s8.core.regs = s7.core.regs from funext fun y => hF.2.1 y (by simp), g6,
      show s6.core.regs = s5.core.regs from funext fun y => fF.2.1 y (by simp)]
  have R9 : ∀ y, y ≠ 8 → s9.core.regs y = s4.core.regs y := fun y hy => by rw [R9', e7 y hy]
  have R4 : ∀ y, y ≠ 6 → y ≠ 8 → s4.core.regs y = s3.core.regs y := fun y a b => dF.2.1 y (by simp [a, b])
  have R3 : ∀ y, y ≠ 2 → y ≠ 3 → y ≠ 4 → y ≠ 5 → y ≠ 6 → y ≠ 7 → s3.core.regs y = s1.core.regs y :=
    fun y a b c d' e f => by rw [c11 y a b c d' e f, r2]
  have M9 : s9.core.mem = s.core.mem := by
    rw [k11, show s8.core.mem = s7.core.mem from funext fun z => hF.2.2.1 z id, g7,
      show s6.core.mem = s5.core.mem from funext fun z => fF.2.2.1 z id, e8,
      show s4.core.mem = s3.core.mem from funext fun z => dF.2.2.1 z id, c12,
      show s2.core.mem = s1.core.mem from funext fun z => bF.2.2.1 z id, a13]
  have I9 : s9.integerMemory = s.integerMemory := by
    rw [k12, show s8.integerMemory = s7.integerMemory from funext fun z => hF.2.2.2 z id, g8,
      show s6.integerMemory = s5.integerMemory from funext fun z => fF.2.2.2 z id, e9,
      show s4.integerMemory = s3.integerMemory from funext fun z => dF.2.2.2 z id, c13,
      show s2.integerMemory = s1.integerMemory from funext fun z => bF.2.2.2 z id, a14]
  have W9 : s9.work = s.work + (9 + u2 + 16 + u4 + 4 + u6 + 3 + u8 + 13) := by
    rw [k13, h3, g9, f3, e10, d3, c14, b3, a15]; ring
  have P1 : ∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 →
      y ≠ 14 → y ≠ 15 → y ≠ 16 → s9.core.ptrs y = s1.core.ptrs y := fun y a b c d' e f g h i j k l => by
    rw [Q9 y e h i j k l, P18 y a b c d' e f g h]
  refine ⟨9 + u2 + 16 + u4 + 4 + u6 + 3 + u8 + 13, ?_, ?_⟩
  · omega
  rw [hrun]
  refine ⟨k1, k2, W9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k3, ?_, ?_, ?_, ?_, k7, k8, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), q0]
  · rw [P1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), a3]
  · rw [P1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), a4]
  · rw [P1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), a5]
  · rw [P1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), a6]
  · rw [Q9 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p8 5 (by decide) (by decide) (by decide), p7 5 (by decide) (by decide), p6 5 (by decide) (by decide),
      p5 5 (by decide) (by decide), p4 5 (by decide), c4 5 (by decide), b4]
  · rw [Q9 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p8 6 (by decide) (by decide) (by decide), p7 6 (by decide) (by decide), e6']
  · rw [Q9 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p8 7 (by decide) (by decide) (by decide), p7 7 (by decide) (by decide), p6 7 (by decide) (by decide),
      p5 7 (by decide) (by decide), d4]
  · rw [Q9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p8 8 (by decide) (by decide) (by decide), p7 8 (by decide) (by decide), f5]
  · rw [Q9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  · rw [Q9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  · rw [k5, h4, p8 6 (by decide) (by decide) (by decide), p7 6 (by decide) (by decide), e6']
    push_cast; omega
  · rw [k6, P18 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), a5]
  · rw [R9 0 (by decide), R4 0 (by decide) (by decide), R3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), a10]
  · rw [R9 1 (by decide), R4 1 (by decide) (by decide), R3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), a11]
  · rw [R9 2 (by decide), R4 2 (by decide) (by decide), c5, r2, a10]
  · rw [R9 4 (by decide), R4 4 (by decide) (by decide), c7, r2, a10]
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun z _ => by rw [M9], fun z _ => by rw [I9]⟩
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hy
      rw [P1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      rcases hy with hy | hy
      · have : y = 0 := by omega
        subst this; rw [q0, hp0]
      · exact a9 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Finset.mem_range, not_lt] at hy
      rw [R9 y (by omega), R4 y (by omega) (by omega), R3 y (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact a12 y (by omega) (by omega)

end DetANN.Thm11

-- ===== T11_PreA2 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- The row table. -/
lemma rb_loop (n d : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h3 : s₀.core.ptrs 3 = n) (h4 : s₀.core.ptrs 4 = d)
    (h15 : s₀.core.ptrs 15 = 64) :
    ∀ k t s, t + k = n → s.core.ptrs 9 = (t : ℤ) → s.core.ptrs 16 = 1 + (t : ℤ) * d →
      (∀ i : ℕ, i < t → s.integerMemory (64 + i) = 1 + (i : ℤ) * d) →
      F11 {9, 12, 16} ∅ (fun _ => False) (fun z => 64 ≤ z ∧ z < 64 + n) s₀ s →
      s.core.pc = 60 → s.halted = false →
      ∃ u, u ≤ k * 6 ∧ (run Q s detTape u).core.pc = 60 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (n : ℤ) ∧ (run Q s detTape u).core.ptrs 16 = 1 + (n : ℤ) * d ∧
          (∀ i : ℕ, i < n → (run Q s detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
          F11 {9, 12, 16} ∅ (fun _ => False) (fun z => 64 ≤ z ∧ z < 64 + n) s₀ (run Q s detTape u)) := by
  intro k t s hk i9 i16 iT iF hpc hh
  refine loop11 (Q := Q) (H := 60) (fun t s => s.core.ptrs 9 = (t : ℤ) ∧ s.core.ptrs 16 = 1 + (t : ℤ) * d ∧
      (∀ i : ℕ, i < t → s.integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      F11 {9, 12, 16} ∅ (fun _ => False) (fun z => 64 ≤ z ∧ z < 64 + n) s₀ s) n 6 ?_ k t s hk
      ⟨i9, i16, iT, iF⟩ hpc hh
  intro t s ht ⟨i9, i16, iT, iF⟩ hpc hh
  have e15 : s.core.ptrs 15 = 64 := by rw [iF.1 15 (by decide), h15]
  have e4 : s.core.ptrs 4 = d := by rw [iF.1 4 (by decide), h4]
  obtain ⟨g1, g2, g3, _, g5, g6, g7, g8, g9, g10, g11, _⟩ :=
    rb_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i9, iF.1 3 (by decide), h3]; exact_mod_cast ht)
  refine ⟨6, le_rfl, g1, g2, g11, by rw [g3, i9]; push_cast; ring, by rw [g5, i16, e4]; push_cast; ring,
    fun i hi => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [g10 _ (by rw [e15, i9]; omega), iT i hi]
    · rw [hi, show (64 : ℤ) + (t : ℕ) = s.core.ptrs 15 + s.core.ptrs 9 by rw [e15, i9], g9, i16]
  · refine f11_trans iF ⟨fun y hy => g6 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy), fun y _ => by rw [g7], fun z _ => by rw [g8], fun z hz => ?_⟩
    exact g10 z (by rw [e15, i9]; intro h; apply hz; constructor <;> omega)

/-- The inner loop of the coordinate tables: `a := a + s`, `m₂` times. -/
lemma xs_loop (M : ℕ) (sv a0 : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M) (h13 : s₀.core.ptrs 13 = sv) :
    ∀ k t s, t + k = M → s.core.ptrs 9 = (t : ℤ) → s.core.ptrs 16 = a0 + t * sv →
      F11 {9, 16} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 79 → s.halted = false →
      ∃ u, u ≤ k * 4 ∧ (run Q s detTape u).core.pc = 79 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (M : ℤ) ∧ (run Q s detTape u).core.ptrs 16 = a0 + M * sv ∧
          F11 {9, 16} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk i9 i16 iF hpc hh
  refine loop11 (Q := Q) (H := 79) (fun t s => s.core.ptrs 9 = (t : ℤ) ∧ s.core.ptrs 16 = a0 + t * sv ∧
      F11 {9, 16} ∅ (fun _ => False) (fun _ => False) s₀ s) M 4 ?_ k t s hk ⟨i9, i16, iF⟩ hpc hh
  intro t s ht ⟨i9, i16, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ :=
    xs_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i9, iF.1 11 (by decide), h11]; exact_mod_cast ht)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring,
    by rw [g4, i16, iF.1 13 (by decide), h13]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

/-- One round of the coordinate tables. -/
lemma xt_body (M sv : ℕ) (XB : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M) (h13 : s₀.core.ptrs 13 = sv)
    (h17 : s₀.core.ptrs 17 = XB) (h18 : s₀.core.ptrs 18 = XB + M) :
    ∀ t s, t < M → (fun (t : ℕ) (s : State) => s.core.ptrs 19 = (t : ℤ) ∧
      (s.core.ptrs 16 = (t : ℤ) * M * sv ∧ s.core.ptrs 12 = (t : ℤ) * sv) ∧
      (∀ j : ℕ, j < t → s.integerMemory (XB + j) = (j : ℤ) * M * sv ∧
        s.integerMemory (XB + M + j) = (j : ℤ) * sv) ∧
      F11 {9, 12, 16, 19, 20} ∅ (fun _ => False) (fun z => XB ≤ z ∧ z < XB + 2 * M) s₀ s) t s →
      s.core.pc = 73 → s.halted = false →
      ∃ u, u ≤ 4 * M + 14 ∧ (run Q s detTape u).core.pc = 73 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ (fun (t : ℕ) (s : State) => s.core.ptrs 19 = (t : ℤ) ∧
      (s.core.ptrs 16 = (t : ℤ) * M * sv ∧ s.core.ptrs 12 = (t : ℤ) * sv) ∧
      (∀ j : ℕ, j < t → s.integerMemory (XB + j) = (j : ℤ) * M * sv ∧
        s.integerMemory (XB + M + j) = (j : ℤ) * sv) ∧
      F11 {9, 12, 16, 19, 20} ∅ (fun _ => False) (fun z => XB ≤ z ∧ z < XB + 2 * M) s₀ s) (t + 1)
        (run Q s detTape u) := by
  intro t s ht ⟨i19, ⟨i16, i12⟩, iT, iF⟩ hpc hh
  have e17 : s.core.ptrs 17 = XB := by rw [iF.1 17 (by decide), h17]
  have e18 : s.core.ptrs 18 = XB + M := by rw [iF.1 18 (by decide), h18]
  have q0 : s.core.ptrs 0 = 0 := by rw [iF.1 0 (by decide), h0]
  have q1 : s.core.ptrs 1 = 1 := by rw [iF.1 1 (by decide), h1]
  have q2 : s.core.ptrs 2 = 2 := by rw [iF.1 2 (by decide), h2]
  have hMpos : (0 : ℤ) < M := by
    have : (t : ℤ) < M := by exact_mod_cast ht
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ :=
    xt_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2 (by rw [i19, iF.1 11 (by decide), h11]; exact_mod_cast ht)
      (by rw [e17, e18]; omega)
  set s1 := run Q s detTape 6 with hs1
  have F1 : F11 {9, 20} ∅ (fun _ => False) (fun z => z = XB + t ∨ z = XB + M + t) s s1 :=
    ⟨fun y hy => a5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), fun y _ => by rw [a6],
      fun z _ => by rw [a7], fun z hz => a10 z (by rw [e17, i19]; intro h; exact hz (Or.inl h))
        (by rw [e18, i19]; intro h; exact hz (Or.inr h))⟩
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ :=
    xs_loop Q c0 Cb K Cp X3 hE M sv (t * M * sv) s1 (by rw [F1.1 0 (by decide), q0])
      (by rw [F1.1 1 (by decide), q1]) (by rw [F1.1 2 (by decide), q2])
      (by rw [F1.1 11 (by decide), iF.1 11 (by decide), h11]) (by rw [F1.1 13 (by decide), iF.1 13 (by decide), h13])
      M 0 s1 (by omega) a3 (by rw [F1.1 16 (by decide), i16]; ring) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _⟩ :=
    xs_exit Q c0 Cb K Cp X3 hE s2 b1 b2 (by rw [bF.1 0 (by decide), F1.1 0 (by decide), q0])
      (by rw [bF.1 1 (by decide), F1.1 1 (by decide), q1]) (by rw [bF.1 2 (by decide), F1.1 2 (by decide), q2])
      (by rw [b4, bF.1 11 (by decide), F1.1 11 (by decide), iF.1 11 (by decide), h11])
  set s3 := run Q s2 detTape 4 with hs3
  have hrun : run Q s detTape (6 + u2 + 4) = s3 := by simp only [run_add]; rfl
  refine ⟨6 + u2 + 4, by omega, by rw [hrun]; exact c1, by rw [hrun]; exact c2, ?_, ?_⟩
  · rw [hrun, c9, b3, a11]; ring
  rw [hrun]
  have P3 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 16 → y ≠ 19 → y ≠ 20 → s3.core.ptrs y = s.core.ptrs y :=
    fun y a b c d' e => by rw [c5 y b d', bF.1 y (by simp [a, c]), F1.1 y (by simp [a, e])]
  have I3 : ∀ z, s3.integerMemory z = s1.integerMemory z := fun z => by
    rw [c8, bF.2.2.2 z id]
  refine ⟨by rw [c4, bF.1 19 (by decide), F1.1 19 (by decide), i19]; push_cast; ring, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [c5 16 (by decide) (by decide), b5]; push_cast; ring
  · rw [c3, bF.1 12 (by decide), F1.1 12 (by decide), i12, bF.1 13 (by decide), F1.1 13 (by decide),
      iF.1 13 (by decide), h13]; push_cast; ring
  · intro j hj
    rw [I3, I3]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [a10 (XB + j) (by rw [e17, i19]; omega) (by rw [e18, i19]; omega),
        a10 (XB + M + j) (by rw [e17, i19]; omega) (by rw [e18, i19]; omega)]
      exact iT j hj
    · rw [hj, show XB + ((t : ℕ) : ℤ) = s.core.ptrs 17 + s.core.ptrs 19 by rw [e17, i19], a8,
        show XB + M + ((t : ℕ) : ℤ) = s.core.ptrs 18 + s.core.ptrs 19 by rw [e18, i19], a9, i16, i12]
      exact ⟨rfl, rfl⟩
  · refine f11_trans iF ⟨fun y hy => ?_, fun y _ => by rw [c6, bF.2.1 y (by simp), a6],
      fun z _ => by rw [c7, bF.2.2.1 z id, a7], fun z hz => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact P3 y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
    · rw [I3]; exact a10 z (by rw [e17, i19]; intro h; apply hz; constructor <;> omega)
        (by rw [e18, i19]; intro h; apply hz; constructor <;> omega)

/-- The coordinate tables `X[x] = x m₂ s` at `XB`, `Y[x] = x s` at `YB = XB + m₂`. -/
lemma xt_loop (M sv : ℕ) (XB : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M) (h13 : s₀.core.ptrs 13 = sv)
    (h17 : s₀.core.ptrs 17 = XB) (h18 : s₀.core.ptrs 18 = XB + M) :
    ∀ k t s, t + k = M → s.core.ptrs 19 = (t : ℤ) → s.core.ptrs 16 = (t : ℤ) * M * sv →
      s.core.ptrs 12 = (t : ℤ) * sv →
      (∀ j : ℕ, j < t → s.integerMemory (XB + j) = (j : ℤ) * M * sv ∧
        s.integerMemory (XB + M + j) = (j : ℤ) * sv) →
      F11 {9, 12, 16, 19, 20} ∅ (fun _ => False) (fun z => XB ≤ z ∧ z < XB + 2 * M) s₀ s →
      s.core.pc = 73 → s.halted = false →
      ∃ u, u ≤ k * (4 * M + 14) ∧ (run Q s detTape u).core.pc = 73 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 19 = (M : ℤ) ∧
          (∀ j : ℕ, j < M → (run Q s detTape u).integerMemory (XB + j) = (j : ℤ) * M * sv ∧
            (run Q s detTape u).integerMemory (XB + M + j) = (j : ℤ) * sv) ∧
          F11 {9, 12, 16, 19, 20} ∅ (fun _ => False) (fun z => XB ≤ z ∧ z < XB + 2 * M) s₀
            (run Q s detTape u)) := by
  intro k t s hk i19 i16 i12 iT iF hpc hh
  obtain ⟨u, a, b, c, d', e, -, f, g⟩ := loop11 (Q := Q) (H := 73) (fun t s => s.core.ptrs 19 = (t : ℤ) ∧
      (s.core.ptrs 16 = (t : ℤ) * M * sv ∧ s.core.ptrs 12 = (t : ℤ) * sv) ∧
      (∀ j : ℕ, j < t → s.integerMemory (XB + j) = (j : ℤ) * M * sv ∧
        s.integerMemory (XB + M + j) = (j : ℤ) * sv) ∧
      F11 {9, 12, 16, 19, 20} ∅ (fun _ => False) (fun z => XB ≤ z ∧ z < XB + 2 * M) s₀ s) M (4 * M + 14)
      (xt_body Q c0 Cb K Cp X3 hE M sv XB s₀ h0 h1 h2 h11 h13 h17 h18) k t s hk ⟨i19, ⟨i16, i12⟩, iT, iF⟩ hpc hh
  exact ⟨u, a, b, c, d', e, f, g⟩

/-- The space for the neighbour table: `top := top + 16`, `d'` times. -/
lemma nbs_loop (dp : ℕ) (top0 : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h5 : s₀.core.ptrs 5 = dp) (h20 : s₀.core.ptrs 20 = 16) :
    ∀ k t s, t + k = dp → s.core.ptrs 9 = (t : ℤ) → s.core.ptrs 14 = top0 + 16 * t →
      F11 {9, 14} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 89 → s.halted = false →
      ∃ u, u ≤ k * 4 ∧ (run Q s detTape u).core.pc = 89 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (dp : ℤ) ∧ (run Q s detTape u).core.ptrs 14 = top0 + 16 * dp ∧
          F11 {9, 14} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro k t s hk i9 i14 iF hpc hh
  refine loop11 (Q := Q) (H := 89) (fun t s => s.core.ptrs 9 = (t : ℤ) ∧ s.core.ptrs 14 = top0 + 16 * t ∧
      F11 {9, 14} ∅ (fun _ => False) (fun _ => False) s₀ s) dp 4 ?_ k t s hk ⟨i9, i14, iF⟩ hpc hh
  intro t s ht ⟨i9, i14, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ :=
    nbs_step Q c0 Cb K Cp X3 hE s hpc hh (by rw [iF.1 0 (by decide), h0]) (by rw [iF.1 1 (by decide), h1])
      (by rw [iF.1 2 (by decide), h2]) (by rw [i9, iF.1 5 (by decide), h5]; exact_mod_cast ht)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring,
    by rw [g4, i14, iF.1 20 (by decide), h20]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

/-- **Phase A2.** From instruction 60 (after phase A1) to the neighbour loop at 98. -/
lemma phaseA2 (n d dp M sv : ℕ) (s : State) (hpc : s.core.pc = 60) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = dp) (h9 : s.core.ptrs 9 = 0) (h11 : s.core.ptrs 11 = M)
    (h13 : s.core.ptrs 13 = sv) (h14 : s.core.ptrs 14 = n + 64) (h15 : s.core.ptrs 15 = 64)
    (h16 : s.core.ptrs 16 = 1) :
    ∃ u, u ≤ 18 + 6 * n + M * (4 * M + 14) + 4 * dp ∧
      (run Q s detTape u).core.pc = 98 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 14 = n + 64 + 2 * M + 17 * dp ∧
      (run Q s detTape u).core.ptrs 17 = n + 64 ∧ (run Q s detTape u).core.ptrs 18 = n + 64 + M ∧
      (run Q s detTape u).core.ptrs 19 = 0 ∧ (run Q s detTape u).core.ptrs 21 = n + 64 + 2 * M ∧
      (run Q s detTape u).core.ptrs 22 = n + 64 + 2 * M + 16 * dp ∧
      (run Q s detTape u).core.ptrs 23 = 0 ∧ (run Q s detTape u).core.ptrs 24 = n + 64 + 2 * M ∧
      (∀ i : ℕ, i < n → (run Q s detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      (∀ j : ℕ, j < M → (run Q s detTape u).integerMemory (n + 64 + j) = (j : ℤ) * M * sv ∧
        (run Q s detTape u).integerMemory (n + 64 + M + j) = (j : ℤ) * sv) ∧
      F11 {9, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24} ∅ (fun _ => False)
        (fun z => 64 ≤ z ∧ z < n + 64 + 2 * M) s (run Q s detTape u) := by
  -- the row table
  obtain ⟨u1, hu1, a1, a2, a3, a4, -, aT, aF⟩ := rb_loop Q c0 Cb K Cp X3 hE n d s h0 h1 h2 h3 h4 h15 n 0 s
    (by omega) (by rw [h9]; simp) (by rw [h16]; simp) (fun i hi => absurd hi (by omega)) (f11_refl _ _ _ _ _)
    hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 16 → s1.core.ptrs y = s.core.ptrs y := fun y a b c =>
    aF.1 y (by simp [a, b, c])
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, _⟩ :=
    rb_exit Q c0 Cb K Cp X3 hE s1 a1 a2 (by rw [p1 0 (by decide) (by decide) (by decide), h0])
      (by rw [p1 1 (by decide) (by decide) (by decide), h1]) (by rw [p1 2 (by decide) (by decide) (by decide), h2])
      (by rw [a4, p1 3 (by decide) (by decide) (by decide), h3])
  set s2 := run Q s1 detTape 8 with hs2
  have p2 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 14 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 →
      s2.core.ptrs y = s.core.ptrs y := fun y a b c d' e f g => by rw [b9 y b c d' e f g, p1 y a b d']
  have e14 : s1.core.ptrs 14 = n + 64 := by rw [p1 14 (by decide) (by decide) (by decide), h14]
  have e11 : s1.core.ptrs 11 = M := by rw [p1 11 (by decide) (by decide) (by decide), h11]
  -- the coordinate tables
  obtain ⟨u3, hu3, c1, c2, c3, c4, cT, cF⟩ := xt_loop Q c0 Cb K Cp X3 hE M sv (n + 64) s2
    (by rw [p2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0])
    (by rw [p2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1])
    (by rw [p2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2])
    (by rw [p2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
    (by rw [p2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13])
    (by rw [b6, e14]) (by rw [b7, e14, e11]) M 0 s2 (by omega) (by rw [b8]; simp) (by rw [b5]; simp)
    (by rw [b3]; simp) (fun j hj => absurd hj (by omega)) (f11_refl _ _ _ _ _) b1 b2
  set s3 := run Q s2 detTape u3 with hs3
  have p3 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 16 → y ≠ 19 → y ≠ 20 → s3.core.ptrs y = s2.core.ptrs y :=
    fun y a b c d' e => cF.1 y (by simp [a, b, c, d', e])
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, _⟩ :=
    xt_exit Q c0 Cb K Cp X3 hE s3 c1 c2
      (by rw [p3 0 (by decide) (by decide) (by decide) (by decide) (by decide),
        p2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0])
      (by rw [p3 1 (by decide) (by decide) (by decide) (by decide) (by decide),
        p2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1])
      (by rw [p3 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        p2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2])
      (by rw [c4, p3 11 (by decide) (by decide) (by decide) (by decide) (by decide),
        p2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
  set s4 := run Q s3 detTape 4 with hs4
  have e14' : s3.core.ptrs 14 = n + 64 + 2 * M := by
    rw [p3 14 (by decide) (by decide) (by decide) (by decide) (by decide), b4, e14, e11]
  have p4 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 14 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 →
      s4.core.ptrs y = s.core.ptrs y := fun y a b c d' e f g h i => by
    rw [d6 y a h i, p3 y a b d' g h, p2 y a b c d' e f g]
  -- the space for the neighbour table
  obtain ⟨u5, hu5, f1, f2, f3, f4, f5, fF⟩ := nbs_loop Q c0 Cb K Cp X3 hE dp (n + 64 + 2 * M) s4
    (by rw [p4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0])
    (by rw [p4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1])
    (by rw [p4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2])
    (by rw [p4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5])
    d4 dp 0 s4 (by omega) (by rw [d3]; simp) (by rw [d6 14 (by decide) (by decide) (by decide), e14']; simp)
    (f11_refl _ _ _ _ _) d1 d2
  set s5 := run Q s4 detTape u5 with hs5
  have p5 : ∀ y, y ≠ 9 → y ≠ 14 → s5.core.ptrs y = s4.core.ptrs y := fun y a b => fF.1 y (by simp [a, b])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, _⟩ :=
    nbs_exit Q c0 Cb K Cp X3 hE s5 f1 f2
      (by rw [p5 0 (by decide) (by decide), p4 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h0])
      (by rw [p5 1 (by decide) (by decide), p4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h1])
      (by rw [p5 2 (by decide) (by decide), p4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h2])
      (by rw [f4, p5 5 (by decide) (by decide), p4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h5])
  set s6 := run Q s5 detTape 6 with hs6
  have hrun : run Q s detTape (u1 + 8 + u3 + 4 + u5 + 6) = s6 := by simp only [run_add]; rfl
  have I6 : ∀ z, s6.integerMemory z = s3.integerMemory z := fun z => by
    rw [g11, fF.2.2.2 z id, d9]
  have I2 : ∀ z, s2.integerMemory z = s1.integerMemory z := fun z => by rw [b12]
  refine ⟨u1 + 8 + u3 + 4 + u5 + 6, ?_, ?_⟩
  · have := hu3; generalize M * (4 * M + 14) = X at this ⊢; omega
  rw [hrun]
  refine ⟨g1, g2, by rw [g12, f3, d10, c3, b13, a3]; ring, by rw [g3, f5, p5 5 (by decide) (by decide), p4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), h5]; push_cast; ring, ?_, ?_, g4,
    ?_, ?_, g6, ?_, ?_, ?_, ?_⟩
  · rw [g8 17 (by decide) (by decide) (by decide) (by decide) (by decide), p5 17 (by decide) (by decide),
      d6 17 (by decide) (by decide) (by decide), p3 17 (by decide) (by decide) (by decide) (by decide) (by decide),
      b6, e14]
  · rw [g8 18 (by decide) (by decide) (by decide) (by decide) (by decide), p5 18 (by decide) (by decide),
      d6 18 (by decide) (by decide) (by decide), p3 18 (by decide) (by decide) (by decide) (by decide) (by decide),
      b7, e14, e11]
  · rw [g8 21 (by decide) (by decide) (by decide) (by decide) (by decide), p5 21 (by decide) (by decide), d5,
      e14']
  · rw [g5, f5] <;> push_cast <;> ring
  · rw [g7, p5 21 (by decide) (by decide), d5, e14']
  · intro i hi
    rw [I6, cF.2.2.2 (64 + (i : ℤ)) (by rintro ⟨h1, -⟩; omega), I2]; exact aT i hi
  · intro j hj
    rw [I6, I6]; exact cT j hj
  · refine ⟨fun y hy => ?_, fun y _ => ?_, fun z _ => ?_, fun z hz => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      obtain ⟨y9, y12, y14, y16, y17, y18, y19, y20, y21, y22, y23, y24⟩ := hy
      rw [g8 y y14 y19 y22 y23 y24, p5 y y9 y14, p4 y y9 y12 y14 y16 y17 y18 y19 y20 y21]
    · rw [g9, fF.2.1 y (by simp), d7, cF.2.1 y (by simp), b10, aF.2.1 y (by simp)]
    · rw [g10, fF.2.2.1 z id, d8, cF.2.2.1 z id, b11, aF.2.2.1 z id]
    · rw [I6, cF.2.2.2 z (by intro h; apply hz; constructor <;> omega), I2,
        aF.2.2.2 z (by intro h; apply hz; constructor <;> omega)]

end DetANN.Thm11

-- ===== T11_PreA3L =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

/-- The neighbour table of the vertices `w < v`. -/
def NTab (s : State) (M S : ℕ) (nbB : ℤ) (dp v : ℕ) : Prop :=
  ∀ w : ℕ, w < v → s.integerMemory (nbB + 16 * dp + w) = nbB + 16 * w ∧
    ∀ o : ℕ, o < 8 →
      s.integerMemory (nbB + 16 * w + o) = nbEnc M S (w / (M * S) : ℕ) (w % (M * S) / S : ℕ) o ∧
      s.integerMemory (nbB + 16 * w + o + 8) = nbEnc M S (w / (M * S) : ℕ) (w % (M * S) / S : ℕ) o + (S - 1)

lemma decode_x (M S x y b : ℕ) (hy : y < M) (hb : b < S) : ((x * M + y) * S + b) / (M * S) = x := by
  have hS : 0 < S := by omega
  have h2 : y * S + b < M * S := by nlinarith
  have hMS : 0 < M * S := by omega
  rw [show (x * M + y) * S + b = (y * S + b) + (M * S) * x by ring,
    Nat.add_mul_div_left _ _ hMS, Nat.div_eq_of_lt h2, zero_add]

lemma decode_y (M S x y b : ℕ) (hy : y < M) (hb : b < S) : ((x * M + y) * S + b) % (M * S) / S = y := by
  have hS : 0 < S := by omega
  have h2 : y * S + b < M * S := by nlinarith
  rw [show (x * M + y) * S + b = (y * S + b) + (M * S) * x by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h2, show y * S + b = b + S * y by ring, Nat.add_mul_div_left _ _ hS,
    Nat.div_eq_of_lt hb, zero_add]

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- One vertex, for `s ∈ {1, 2}`. -/
lemma vb_body (S : ℕ) (hS : S = 1 ∨ S = 2) (M : ℕ) (XB nA p : ℤ) (x y b v : ℕ) (s : State)
    (hpc : s.core.pc = 102) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1)
    (h2 : s.core.ptrs 2 = 2) (h11 : s.core.ptrs 11 = M) (h13 : s.core.ptrs 13 = S)
    (h17 : s.core.ptrs 17 = XB) (h18 : s.core.ptrs 18 = XB + M) (h19 : s.core.ptrs 19 = x)
    (h22 : s.core.ptrs 22 = nA) (h23 : s.core.ptrs 23 = v) (h24 : s.core.ptrs 24 = p)
    (h25 : s.core.ptrs 25 = y) (h26 : s.core.ptrs 26 = b) (hb : b < S) (hx : x < M) (hy : y < M)
    (hT : VTab s M S XB) (hs1 : XB + 2 * M ≤ p) (hs2 : p + 16 ≤ nA) :
    ∃ u, u ≤ 420 ∧ (run Q s detTape u).core.pc = 102 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 23 = v + 1 ∧ (run Q s detTape u).core.ptrs 24 = p + 16 ∧
      (run Q s detTape u).core.ptrs 26 = b + 1 ∧
      (run Q s detTape u).integerMemory (nA + v) = p ∧
      (∀ o : ℕ, o < 8 → (run Q s detTape u).integerMemory (p + o) = nbEnc M S x y o ∧
        (run Q s detTape u).integerMemory (p + o + 8) = nbEnc M S x y o + (S - 1)) ∧
      F11 {20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34} ∅ (fun _ => False)
        (fun z => z = nA + v ∨ (p ≤ z ∧ z < p + 16)) s (run Q s detTape u) := by
  rcases hS with rfl | rfl
  · simp only [Nat.cast_one] at h13 hT ⊢
    exact outer_pre_nbr_vertex_s1 Q c0 Cb K Cp X3 hE M XB nA p x y b v s hpc hh h0 h1 h2 h11 h13 h17 h18 h19 h22 h23 h24
      h25 h26 hb hx hy hT hs1 hs2
  · simp only [Nat.cast_ofNat] at h13 hT ⊢
    exact outer_pre_nbr_vertex_s2 Q c0 Cb K Cp X3 hE M XB nA p x y b v s hpc hh h0 h1 h2 h11 h13 h17 h18 h19 h22 h23 h24
      h25 h26 hb hx hy hT hs1 hs2

omit hE in
lemma vlt (M S x y t : ℕ) (hx : x < M) (hy : y < M) (ht : t < S) : (x * M + y) * S + t < M * M * S := by
  have : x * M + y < M * M := by nlinarith
  nlinarith

/-- The pointers written by one vertex. -/
abbrev VW : Finset ℕ := {20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34}

/-- The `s` vertices `(x, y, b)`, `b < s`. -/
lemma vb_loop (S : ℕ) (hS : S = 1 ∨ S = 2) (M dp : ℕ) (hdp : dp = M * M * S) (XB nbB : ℤ) (x y : ℕ)
    (hx : x < M) (hy : y < M) (hsep : XB + 2 * M ≤ nbB) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M)
    (h13 : s₀.core.ptrs 13 = S) (h17 : s₀.core.ptrs 17 = XB) (h18 : s₀.core.ptrs 18 = XB + M)
    (h19 : s₀.core.ptrs 19 = x) (h22 : s₀.core.ptrs 22 = nbB + 16 * dp) (h25 : s₀.core.ptrs 25 = y)
    (hT : VTab s₀ M S XB) :
    ∀ k t s, t + k = S → s.core.ptrs 26 = (t : ℤ) → s.core.ptrs 23 = (((x * M + y) * S + t : ℕ) : ℤ) →
      s.core.ptrs 24 = nbB + 16 * ((x * M + y) * S + t : ℕ) → NTab s M S nbB dp ((x * M + y) * S + t) →
      F11 VW ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s →
      s.core.pc = 102 → s.halted = false →
      ∃ u, u ≤ k * 420 ∧ (run Q s detTape u).core.pc = 102 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 26 = (S : ℤ) ∧
          (run Q s detTape u).core.ptrs 23 = (((x * M + y) * S + S : ℕ) : ℤ) ∧
          (run Q s detTape u).core.ptrs 24 = nbB + 16 * ((x * M + y) * S + S : ℕ) ∧
          NTab (run Q s detTape u) M S nbB dp ((x * M + y) * S + S) ∧
          F11 VW ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ (run Q s detTape u)) := by
  intro k t s hk i26 i23 i24 iN iF hpc hh
  refine loop11 (Q := Q) (H := 102) (fun t s => s.core.ptrs 26 = (t : ℤ) ∧
      s.core.ptrs 23 = (((x * M + y) * S + t : ℕ) : ℤ) ∧ s.core.ptrs 24 = nbB + 16 * ((x * M + y) * S + t : ℕ) ∧
      NTab s M S nbB dp ((x * M + y) * S + t) ∧
      F11 VW ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s) S 420 ?_ k t s hk
      ⟨i26, i23, i24, iN, iF⟩ hpc hh
  intro t s ht ⟨i26, i23, i24, iN, iF⟩ hpc hh
  have hv := vlt M S x y t hx hy ht
  set v := (x * M + y) * S + t with hvdef
  have hvd : v < dp := by rw [hdp]; exact hv
  have hTs : VTab s M S XB := fun j hj => by
    rw [iF.2.2.2 _ (by rintro ⟨h, -⟩; omega), iF.2.2.2 _ (by rintro ⟨h, -⟩; omega)]; exact hT j hj
  obtain ⟨u, hu, b1, b2, b3, b4, b5, b6, b7, b8, bF⟩ :=
    vb_body Q c0 Cb K Cp X3 hE S hS M XB (nbB + 16 * dp) (nbB + 16 * v) x y t v s hpc hh
      ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
      ((iF.1 11 (by decide)).trans h11) ((iF.1 13 (by decide)).trans h13) ((iF.1 17 (by decide)).trans h17)
      ((iF.1 18 (by decide)).trans h18) ((iF.1 19 (by decide)).trans h19) ((iF.1 22 (by decide)).trans h22)
      i23 i24 ((iF.1 25 (by decide)).trans h25) i26 ht hx hy hTs (by omega) (by omega)
  refine ⟨u, hu, b1, b2, b3, by rw [b6]; push_cast; ring, by rw [b4, hvdef]; push_cast; ring,
    by rw [b5, hvdef]; push_cast; ring, ?_, f11_trans iF (f11_mono bF (subset_refl _) (subset_refl _) (fun _ h => h)
      (fun z h => by rcases h with h | h <;> omega))⟩
  intro w hw
  rcases Nat.lt_succ_iff_lt_or_eq.1 (show w < v + 1 by omega) with hw | hw
  · obtain ⟨n1, n2⟩ := iN w hw
    refine ⟨by rw [bF.2.2.2 _ (by rintro (h | h) <;> omega), n1], fun o ho => ?_⟩
    rw [bF.2.2.2 _ (by rintro (h | h) <;> omega), bF.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact n2 o ho
  · subst hw
    have dx := decode_x M S x y t hy ht
    have dy := decode_y M S x y t hy ht
    refine ⟨by rw [b7], fun o ho => ?_⟩
    rw [dx, dy]
    exact b8 o ho

omit hE in
lemma ntab_congr {s s' : State} {M S : ℕ} {nbB : ℤ} {dp v v' : ℕ} (h : s'.integerMemory = s.integerMemory)
    (hv : v' = v) (hN : NTab s M S nbB dp v) : NTab s' M S nbB dp v' := by
  subst hv; unfold NTab at *; rw [h]; exact hN

abbrev VW2 : Finset ℕ := {20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34}

/-- The column `x`: `y = 0, …, m₂ - 1`. -/
lemma vy_loop (S : ℕ) (hS : S = 1 ∨ S = 2) (M dp : ℕ) (hdp : dp = M * M * S) (XB nbB : ℤ) (x : ℕ)
    (hx : x < M) (hsep : XB + 2 * M ≤ nbB) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M)
    (h13 : s₀.core.ptrs 13 = S) (h17 : s₀.core.ptrs 17 = XB) (h18 : s₀.core.ptrs 18 = XB + M)
    (h19 : s₀.core.ptrs 19 = x) (h22 : s₀.core.ptrs 22 = nbB + 16 * dp) (hT : VTab s₀ M S XB) :
    ∀ k t s, t + k = M → s.core.ptrs 25 = (t : ℤ) → s.core.ptrs 23 = (((x * M + t) * S : ℕ) : ℤ) →
      s.core.ptrs 24 = nbB + 16 * ((x * M + t) * S : ℕ) → NTab s M S nbB dp ((x * M + t) * S) →
      F11 VW2 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s →
      s.core.pc = 100 → s.halted = false →
      ∃ u, u ≤ k * (5 + S * 420) ∧ (run Q s detTape u).core.pc = 100 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 25 = (M : ℤ) ∧
          (run Q s detTape u).core.ptrs 23 = (((x * M + M) * S : ℕ) : ℤ) ∧
          (run Q s detTape u).core.ptrs 24 = nbB + 16 * ((x * M + M) * S : ℕ) ∧
          NTab (run Q s detTape u) M S nbB dp ((x * M + M) * S) ∧
          F11 VW2 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ (run Q s detTape u)) := by
  intro k t s hk i25 i23 i24 iN iF hpc hh
  refine loop11 (Q := Q) (H := 100) (fun t s => s.core.ptrs 25 = (t : ℤ) ∧
      s.core.ptrs 23 = (((x * M + t) * S : ℕ) : ℤ) ∧ s.core.ptrs 24 = nbB + 16 * ((x * M + t) * S : ℕ) ∧
      NTab s M S nbB dp ((x * M + t) * S) ∧
      F11 VW2 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s) M (5 + S * 420) ?_ k t s hk
      ⟨i25, i23, i24, iN, iF⟩ hpc hh
  intro t s ht ⟨i25, i23, i24, iN, iF⟩ hpc hh
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ :=
    vy_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2 (by rw [i25, (iF.1 11 (by decide)).trans h11]; exact_mod_cast ht)
  set s1 := run Q s detTape 2 with hs1
  have F1 : F11 VW2 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s1 :=
    f11_trans iF ⟨fun y' hy' => a4 y' (by rintro rfl; simp at hy'), fun y' _ => by rw [a5], fun z _ => by rw [a6],
      fun z _ => by rw [a7]⟩
  have hT1 : VTab s1 M S XB := fun j hj => by
    rw [F1.2.2.2 _ (by rintro ⟨h, -⟩; omega), F1.2.2.2 _ (by rintro ⟨h, -⟩; omega)]; exact hT j hj
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, b6, b7, bF⟩ :=
    vb_loop Q c0 Cb K Cp X3 hE S hS M dp hdp XB nbB x t hx ht hsep s1 ((F1.1 0 (by decide)).trans h0)
      ((F1.1 1 (by decide)).trans h1) ((F1.1 2 (by decide)).trans h2) ((F1.1 11 (by decide)).trans h11)
      ((F1.1 13 (by decide)).trans h13) ((F1.1 17 (by decide)).trans h17) ((F1.1 18 (by decide)).trans h18)
      ((F1.1 19 (by decide)).trans h19) ((F1.1 22 (by decide)).trans h22) (by rw [a4 25 (by decide), i25]) hT1
      S 0 s1 (by omega) (by rw [a3]; simp) (by rw [a4 23 (by decide), i23]; simp)
      (by rw [a4 24 (by decide), i24]; simp) (ntab_congr a7 (by simp) iN)
      (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ :=
    vb_exit Q c0 Cb K Cp X3 hE s2 b1 b2 ((bF.1 0 (by decide)).trans ((F1.1 0 (by decide)).trans h0))
      ((bF.1 1 (by decide)).trans ((F1.1 1 (by decide)).trans h1))
      ((bF.1 2 (by decide)).trans ((F1.1 2 (by decide)).trans h2))
      (by rw [b4, (bF.1 13 (by decide)).trans ((F1.1 13 (by decide)).trans h13)])
  set s3 := run Q s2 detTape 3 with hs3
  refine ⟨2 + u2 + 3, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2, ← hs3]
  refine ⟨c1, c2, by rw [c8, b3, a8]; ring, ?_, ?_, ?_, ntab_congr c7 (by ring) b7, ?_⟩
  · rw [c3, bF.1 25 (by decide), a4 25 (by decide), i25]; push_cast; ring
  · rw [c4 23 (by decide), b5]; push_cast; ring
  · rw [c4 24 (by decide), b6]; push_cast; ring
  · exact f11_trans F1 (f11_trans (f11_mono bF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      ⟨fun y' hy' => c4 y' (by rintro rfl; simp at hy'), fun y' _ => by rw [c5], fun z _ => by rw [c6],
        fun z _ => by rw [c7]⟩)

abbrev VW3 : Finset ℕ := {19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34}

/-- The rows `x = 0, …, m₂ - 1`. -/
lemma vx_loop (S : ℕ) (hS : S = 1 ∨ S = 2) (M dp : ℕ) (hdp : dp = M * M * S) (XB nbB : ℤ)
    (hsep : XB + 2 * M ≤ nbB) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h11 : s₀.core.ptrs 11 = M)
    (h13 : s₀.core.ptrs 13 = S) (h17 : s₀.core.ptrs 17 = XB) (h18 : s₀.core.ptrs 18 = XB + M)
    (h22 : s₀.core.ptrs 22 = nbB + 16 * dp) (hT : VTab s₀ M S XB) :
    ∀ k t s, t + k = M → s.core.ptrs 19 = (t : ℤ) → s.core.ptrs 23 = ((t * M * S : ℕ) : ℤ) →
      s.core.ptrs 24 = nbB + 16 * (t * M * S : ℕ) → NTab s M S nbB dp (t * M * S) →
      F11 VW3 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s →
      s.core.pc = 98 → s.halted = false →
      ∃ u, u ≤ k * (5 + M * (5 + S * 420)) ∧ (run Q s detTape u).core.pc = 98 ∧
        (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 19 = (M : ℤ) ∧
          (run Q s detTape u).core.ptrs 23 = ((M * M * S : ℕ) : ℤ) ∧
          (run Q s detTape u).core.ptrs 24 = nbB + 16 * (M * M * S : ℕ) ∧
          NTab (run Q s detTape u) M S nbB dp (M * M * S) ∧
          F11 VW3 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ (run Q s detTape u)) := by
  intro k t s hk i19 i23 i24 iN iF hpc hh
  refine loop11 (Q := Q) (H := 98) (fun t s => s.core.ptrs 19 = (t : ℤ) ∧
      s.core.ptrs 23 = ((t * M * S : ℕ) : ℤ) ∧ s.core.ptrs 24 = nbB + 16 * (t * M * S : ℕ) ∧
      NTab s M S nbB dp (t * M * S) ∧
      F11 VW3 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s) M (5 + M * (5 + S * 420)) ?_
      k t s hk ⟨i19, i23, i24, iN, iF⟩ hpc hh
  intro t s ht ⟨i19, i23, i24, iN, iF⟩ hpc hh
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ :=
    vx_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2 (by rw [i19, (iF.1 11 (by decide)).trans h11]; exact_mod_cast ht)
  set s1 := run Q s detTape 2 with hs1
  have F1 : F11 VW3 ∅ (fun _ => False) (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s₀ s1 :=
    f11_trans iF ⟨fun y' hy' => a4 y' (by rintro rfl; simp at hy'), fun y' _ => by rw [a5], fun z _ => by rw [a6],
      fun z _ => by rw [a7]⟩
  have hT1 : VTab s1 M S XB := fun j hj => by
    rw [F1.2.2.2 _ (by rintro ⟨h, -⟩; omega), F1.2.2.2 _ (by rintro ⟨h, -⟩; omega)]; exact hT j hj
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, b6, b7, bF⟩ :=
    vy_loop Q c0 Cb K Cp X3 hE S hS M dp hdp XB nbB t ht hsep s1 ((F1.1 0 (by decide)).trans h0)
      ((F1.1 1 (by decide)).trans h1) ((F1.1 2 (by decide)).trans h2) ((F1.1 11 (by decide)).trans h11)
      ((F1.1 13 (by decide)).trans h13) ((F1.1 17 (by decide)).trans h17) ((F1.1 18 (by decide)).trans h18)
      (by rw [a4 19 (by decide), i19]) ((F1.1 22 (by decide)).trans h22) hT1
      M 0 s1 (by omega) (by rw [a3]; simp) (by rw [a4 23 (by decide), i23]; simp)
      (by rw [a4 24 (by decide), i24]; simp) (ntab_congr a7 (by simp) iN)
      (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ :=
    vy_exit Q c0 Cb K Cp X3 hE s2 b1 b2 ((bF.1 0 (by decide)).trans ((F1.1 0 (by decide)).trans h0))
      ((bF.1 1 (by decide)).trans ((F1.1 1 (by decide)).trans h1))
      ((bF.1 2 (by decide)).trans ((F1.1 2 (by decide)).trans h2))
      (by rw [b4, (bF.1 11 (by decide)).trans ((F1.1 11 (by decide)).trans h11)])
  set s3 := run Q s2 detTape 3 with hs3
  refine ⟨2 + u2 + 3, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2, ← hs3]
  refine ⟨c1, c2, by rw [c8, b3, a8]; ring, ?_, ?_, ?_, ntab_congr c7 (by ring) b7, ?_⟩
  · rw [c3, bF.1 19 (by decide), a4 19 (by decide), i19]; push_cast; ring
  · rw [c4 23 (by decide), b5]; push_cast; ring
  · rw [c4 24 (by decide), b6]; push_cast; ring
  · exact f11_trans F1 (f11_trans (f11_mono bF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      ⟨fun y' hy' => c4 y' (by rintro rfl; simp at hy'), fun y' _ => by rw [c5], fun z _ => by rw [c6],
        fun z _ => by rw [c7]⟩)

/-- **Phase A3.** From instruction 98 (after phase A2) to the walk loop at 365: the neighbour table of
all `d' = m₂² s` vertices. -/
lemma phaseA3 (S : ℕ) (hS : S = 1 ∨ S = 2) (M dp ℓ : ℕ) (hdp : dp = M * M * S) (XB nbB : ℤ)
    (hsep : XB + 2 * M ≤ nbB) (s : State) (hpc : s.core.pc = 98) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h7 : s.core.ptrs 7 = ℓ)
    (h11 : s.core.ptrs 11 = M) (h13 : s.core.ptrs 13 = S) (h14 : s.core.ptrs 14 = nbB + 17 * dp)
    (h17 : s.core.ptrs 17 = XB) (h18 : s.core.ptrs 18 = XB + M) (h19 : s.core.ptrs 19 = 0)
    (h22 : s.core.ptrs 22 = nbB + 16 * dp) (h23 : s.core.ptrs 23 = 0) (h24 : s.core.ptrs 24 = nbB)
    (hT : VTab s M S XB) :
    ∃ u, u ≤ 6 + M * (5 + M * (5 + S * 420)) ∧ (run Q s detTape u).core.pc = 365 ∧
      (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 14 = nbB + 17 * dp + ℓ ∧ (run Q s detTape u).core.ptrs 23 = 0 ∧
      (run Q s detTape u).core.ptrs 35 = nbB + 17 * dp ∧ (run Q s detTape u).core.ptrs 36 = nbB + 17 * dp + ℓ ∧
      (run Q s detTape u).core.ptrs 37 = nbB + 17 * dp + ℓ ∧
      NTab (run Q s detTape u) M S nbB dp dp ∧
      F11 {14, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37} ∅ (fun _ => False)
        (fun z => nbB ≤ z ∧ z < nbB + 17 * dp) s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, a6, a7, aF⟩ :=
    vx_loop Q c0 Cb K Cp X3 hE S hS M dp hdp XB nbB hsep s h0 h1 h2 h11 h13 h17 h18 h22 hT M 0 s (by omega)
      (by rw [h19]; simp) (by rw [h23]; simp) (by rw [h24]; simp) (fun w hw => absurd hw (by simp))
      (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _⟩ :=
    vx_exit Q c0 Cb K Cp X3 hE s1 a1 a2 ((aF.1 0 (by decide)).trans h0) ((aF.1 1 (by decide)).trans h1)
      ((aF.1 2 (by decide)).trans h2) (by rw [a4, (aF.1 11 (by decide)).trans h11])
  have e14 := (aF.1 14 (by decide)).trans h14
  have e7 := (aF.1 7 (by decide)).trans h7
  refine ⟨u1 + 6, by linarith only [hu1], ?_⟩
  rw [run_add, ← hs1]
  refine ⟨b1, b2, by rw [b12, a3]; ring, by rw [b3, e14, e7], b4, by rw [b5, e14],
    by rw [b6, e14, e7], by rw [b7, e14, e7], ntab_congr b11 (by rw [hdp]) a7, ?_⟩
  refine f11_trans (f11_mono aF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
    ⟨fun y' hy' => b8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'), fun y' _ => by rw [b9], fun z _ => by rw [b10],
      fun z _ => by rw [b11]⟩

end DetANN.Thm11

-- ===== T11_NbrMath =====
namespace DetANN.Thm11

lemma finEquiv_apply_eq {n : ℕ} [NeZero n] (i : Fin n) : ZMod.finEquiv n i = ((i : ℕ) : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact (ZMod.natCast_zmod_val (n := m + 1) i).symm

lemma finEquiv_symm_val {n : ℕ} [NeZero n] (z : ZMod n) :
    ((((ZMod.finEquiv n : Fin n ≃ ZMod n)).symm z : Fin n) : ℕ) = z.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- The value of an integer combination in `ZMod n`, as a natural number. -/
lemma zmod_val_int {n : ℕ} [NeZero n] (a : ℤ) : (((a : ZMod n).val : ℕ) : ℤ) = a % n := ZMod.val_intCast a

lemma lemma71Nbr_val (k : ℕ) (v : Fin (2 ^ k)) (o : Fin 16) :
    ((lemma71Nbr k v o : ℕ) : ℤ) =
      ((((lemma71Base k (lemma71Equiv k v) o).1.val : ℕ) * 2 ^ (k / 2) +
        (lemma71Base k (lemma71Equiv k v) o).2.1.val) * (k % 2 + 1) +
        ((lemma71Base k (lemma71Equiv k v) o).2.2 : ℕ) : ℕ) := by
  unfold lemma71Nbr lemma71Equiv
  simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm,
    finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Equiv.refl_symm,
    Equiv.refl_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv_symm]
  rw [finEquiv_symm_val, finEquiv_symm_val]
  push_cast; ring

end DetANN.Thm11

namespace DetANN.Thm11

lemma lemma71Equiv_fst (k : ℕ) (v : Fin (2 ^ k)) :
    (lemma71Equiv k v).1 = (((v : ℕ) / (2 ^ (k / 2) * (k % 2 + 1)) : ℕ) : ZMod (2 ^ (k / 2))) := by
  unfold lemma71Equiv
  simp [finProdFinEquiv_symm_apply, finEquiv_apply_eq, Fin.divNat]

lemma lemma71Equiv_snd (k : ℕ) (v : Fin (2 ^ k)) :
    (lemma71Equiv k v).2.1 = ((((v : ℕ) % (2 ^ (k / 2) * (k % 2 + 1))) / (k % 2 + 1) : ℕ) : ZMod (2 ^ (k / 2))) := by
  unfold lemma71Equiv
  simp [finProdFinEquiv_symm_apply, finEquiv_apply_eq, Fin.divNat, Fin.modNat]

end DetANN.Thm11

namespace DetANN.Thm11

/-- The coordinates of a vertex: `v = (x m + y) s + b`. -/
def vX (k : ℕ) (v : ℕ) : ℕ := v / (2 ^ (k / 2) * (k % 2 + 1))

def vY (k : ℕ) (v : ℕ) : ℕ := v % (2 ^ (k / 2) * (k % 2 + 1)) / (k % 2 + 1)

lemma base_fst (k : ℕ) (v : Fin (2 ^ k)) (o : ℕ) (ho : o < 16) :
    (lemma71Base k (lemma71Equiv k v) ⟨o, ho⟩).1 =
      ((nbRawX (vX k v) (vY k v) (o % 8) : ℤ) : ZMod (2 ^ (k / 2))) := by
  simp only [lemma71Base]
  rw [lemma71Equiv_fst, lemma71Equiv_snd, show (v : ℕ) / (2 ^ (k / 2) * (k % 2 + 1)) = vX k v from rfl,
    show (v : ℕ) % (2 ^ (k / 2) * (k % 2 + 1)) / (k % 2 + 1) = vY k v from rfl]
  interval_cases o <;> simp [mggNbr, nbRawX]

lemma base_snd (k : ℕ) (v : Fin (2 ^ k)) (o : ℕ) (ho : o < 16) :
    (lemma71Base k (lemma71Equiv k v) ⟨o, ho⟩).2.1 =
      ((nbRawY (vX k v) (vY k v) (o % 8) : ℤ) : ZMod (2 ^ (k / 2))) := by
  simp only [lemma71Base]
  rw [lemma71Equiv_fst, lemma71Equiv_snd, show (v : ℕ) / (2 ^ (k / 2) * (k % 2 + 1)) = vX k v from rfl,
    show (v : ℕ) % (2 ^ (k / 2) * (k % 2 + 1)) / (k % 2 + 1) = vY k v from rfl]
  interval_cases o <;> simp [mggNbr, nbRawY]

lemma base_thd (k : ℕ) (v : Fin (2 ^ k)) (o : ℕ) (ho : o < 16) :
    ((lemma71Base k (lemma71Equiv k v) ⟨o, ho⟩).2.2 : ℕ) = (o / 8) % (k % 2 + 1) := by
  simp [lemma71Base]

/-- **The code of a Lemma 7.1 neighbour.** -/
lemma lemma71Nbr_code (k : ℕ) (v : Fin (2 ^ k)) (o : ℕ) (ho : o < 16) :
    ((lemma71Nbr k v ⟨o, ho⟩ : ℕ) : ℤ) =
      nbEnc ((2 ^ (k / 2) : ℕ) : ℤ) ((k % 2 + 1 : ℕ) : ℤ) (vX k v) (vY k v) (o % 8) +
        (((o / 8) % (k % 2 + 1) : ℕ) : ℤ) := by
  rw [lemma71Nbr_val, base_fst k v o ho, base_snd k v o ho, base_thd k v o ho]
  push_cast
  rw [zmod_val_int, zmod_val_int]
  unfold nbEnc
  push_cast
  ring

end DetANN.Thm11

-- ===== T11_NbrTab =====
namespace DetANN.Thm11

open PNormReg

lemma nbr_table (k : ℕ) (nbB : ℤ) (s : State)
    (hN : NTab s (2 ^ (k / 2)) (k % 2 + 1) nbB (2 ^ k) (2 ^ k)) (v : Fin (2 ^ k)) :
    s.integerMemory (nbB + 16 * (2 ^ k : ℕ) + v) = nbB + 16 * v ∧
      ∀ o : Fin 16, s.integerMemory (nbB + 16 * v + o) = (lemma71Nbr k v o : ℕ) := by
  obtain ⟨n1, n2⟩ := hN v v.isLt
  refine ⟨n1, fun o => ?_⟩
  have hc := lemma71Nbr_code k v o o.isLt
  rcases Nat.lt_or_ge (o : ℕ) 8 with ho | ho
  · rw [(n2 o ho).1, show (⟨(o : ℕ), o.isLt⟩ : Fin 16) = o from rfl] at *
    rw [hc, Nat.mod_eq_of_lt ho, Nat.div_eq_of_lt ho]
    simp [vX, vY]
  · obtain ⟨o', ho'⟩ : ∃ o' : ℕ, (o : ℕ) = o' + 8 := ⟨o - 8, by omega⟩
    have h8 : o' < 8 := by omega
    have e : nbB + 16 * (v : ℕ) + (o : ℕ) = nbB + 16 * (v : ℕ) + o' + 8 := by rw [ho']; push_cast; ring
    rw [show ((o : ℕ) : ℤ) = ((o : ℕ) : ℤ) from rfl, e, (n2 o' h8).2, hc, ho',
      show (o' + 8) % 8 = o' by omega, show (o' + 8) / 8 = 1 by omega]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, vX, vY]

end DetANN.Thm11

-- ===== T11_Digits =====
namespace DetANN.Thm11

lemma dig_lt (c j : ℕ) : dig c j < 16 := Nat.mod_lt _ (by norm_num)

lemma mod_pow16_succ (c i : ℕ) : c % 16 ^ (i + 1) = c % 16 ^ i + 16 ^ i * dig c i := by
  unfold dig
  rw [pow_succ, Nat.mod_mul, add_comm]

/-- Trailing digits all 15. -/
lemma low15 (c : ℕ) : ∀ i, (∀ j < i, dig c j = 15) → c % 16 ^ i = 16 ^ i - 1 := by
  intro i
  induction i with
  | zero => intro _; simp [Nat.mod_one]
  | succ i ih =>
    intro h
    rw [mod_pow16_succ, ih (fun j hj => h j (by omega)), h i (by omega)]
    have : 1 ≤ 16 ^ i := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

lemma dig_mul_pow (Q i j : ℕ) (hj : j < i) : dig (Q * 16 ^ i) j = 0 := by
  unfold dig
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  rw [pow_add, show Q * (16 ^ j * 16 ^ (m + 1)) = 16 ^ j * (Q * 16 ^ (m + 1)) by ring,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact Nat.mod_eq_zero_of_dvd ⟨Q * 16 ^ m, by rw [pow_succ]; ring⟩

/-- **Increment** with `i` trailing 15s and digit `i < 15`. -/
lemma dig_succ (c i : ℕ) (h : ∀ j < i, dig c j = 15) (hi : dig c i < 15) :
    (∀ j < i, dig (c + 1) j = 0) ∧ dig (c + 1) i = dig c i + 1 ∧ ∀ j, i < j → dig (c + 1) j = dig c j := by
  have hm := low15 c i h
  have hP : 0 < 16 ^ i := by positivity
  set P := 16 ^ i with hPdef
  have hdiv := Nat.div_add_mod c P
  set Qv := c / P with hQ
  have hc1 : c + 1 = (Qv + 1) * P := by
    have h1 : P * Qv + (P - 1) = c := by rw [← hm]; exact hdiv
    rw [add_mul, one_mul, mul_comm Qv P]; omega
  have hq : Qv % 16 < 15 := by unfold dig at hi; rwa [← hPdef, ← hQ] at hi
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [hc1, hPdef]; exact dig_mul_pow _ _ _ hj
  · unfold dig
    rw [← hPdef, hc1, Nat.mul_div_cancel _ hP, ← hQ]
    omega
  · unfold dig
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    rw [pow_add, ← hPdef, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hc1,
      Nat.mul_div_cancel _ hP, ← hQ, pow_succ, mul_comm (16 ^ m) 16, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    congr 2
    omega

/-- All `ℓ` digits 15: the counter wraps to `16^ℓ`. -/
lemma all15 (c ℓ : ℕ) (hc : c < 16 ^ ℓ) (h : ∀ j < ℓ, dig c j = 15) : c + 1 = 16 ^ ℓ := by
  have := low15 c ℓ h
  rw [Nat.mod_eq_of_lt hc] at this
  have : 1 ≤ 16 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  omega

lemma dig_pow (ℓ j : ℕ) (hj : j < ℓ) : dig (16 ^ ℓ) j = 0 := by
  have := dig_mul_pow 1 ℓ j hj; simpa using this

lemma dig_zero (j : ℕ) : dig 0 j = 0 := by simp [dig]

section Walk

variable {V : Type} (nbr : V → Fin 16 → V)

end Walk

end DetANN.Thm11

-- ===== T11_PreA4 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

/-- The neighbour table and its row pointers (from phase A3). -/
def NbOK (s : State) (k : ℕ) (nbB : ℤ) : Prop :=
  ∀ v : Fin (2 ^ k), s.integerMemory (nbB + 16 * (2 ^ k : ℕ) + v) = nbB + 16 * v ∧
    ∀ o : Fin 16, s.integerMemory (nbB + 16 * v + o) = (lemma71Nbr k v o : ℕ)

/-- The digit cells hold the digits of `c`. -/
def DigOK (s : State) (digB : ℤ) (ℓ c : ℕ) : Prop := ∀ j : ℕ, j < ℓ → s.integerMemory (digB + j) = dig c j

/-- The walk cells of vertex `v`, counters `c' < c`. -/
def WCells (s : State) (k ℓ : ℕ) (wB : ℤ) (W16 v : ℕ) (hv : v < 2 ^ k) (c : ℕ) : Prop :=
  ∀ c' : ℕ, c' < c → s.integerMemory (wB + (v * W16 : ℕ) + c') =
    ((wIter (lemma71Nbr k) (digw c') ℓ ⟨v, hv⟩ : Fin (2 ^ k)) : ℕ)

lemma nbok_frame {s₀ s : State} {k : ℕ} {nbB : ℤ} {Wp Wr : Finset ℕ} {Wm Wi : ℤ → Prop}
    (hF : F11 Wp Wr Wm Wi s₀ s) (hW : ∀ z, Wi z → nbB + 17 * (2 ^ k : ℕ) ≤ z) (hN : NbOK s₀ k nbB) :
    NbOK s k nbB := by
  intro v
  have hv := v.isLt
  obtain ⟨n1, n2⟩ := hN v
  refine ⟨by rw [hF.2.2.2 _ (fun h => by have := hW _ h; omega), n1], fun o => ?_⟩
  have ho := o.isLt
  rw [hF.2.2.2 _ (fun h => by have := hW _ h; omega), n2 o]

abbrev WVp : Finset ℕ := {9, 20, 23, 33, 34, 37, 38, 39}

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- The walk of counter `c` from `v`: `cur := nb[cur][digit i]`, `ℓ` times. -/
lemma ws_loop (k ℓ c : ℕ) (nbB digB : ℤ) (v : Fin (2 ^ k)) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ)
    (h22 : s₀.core.ptrs 22 = nbB + 16 * (2 ^ k : ℕ)) (h35 : s₀.core.ptrs 35 = digB)
    (hN : NbOK s₀ k nbB) (hD : DigOK s₀ digB ℓ c) :
    ∀ m i s, i + m = ℓ → s.core.ptrs 9 = (i : ℤ) →
      s.core.ptrs 39 = (((wIter (lemma71Nbr k) (digw c) i v : Fin (2 ^ k)) : ℕ) : ℤ) →
      F11 {9, 20, 33, 34, 39} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 376 → s.halted = false →
      ∃ u, u ≤ m * 9 ∧ (run Q s detTape u).core.pc = 376 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (ℓ : ℤ) ∧
          (run Q s detTape u).core.ptrs 39 = (((wIter (lemma71Nbr k) (digw c) ℓ v : Fin (2 ^ k)) : ℕ) : ℤ) ∧
          F11 {9, 20, 33, 34, 39} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i39 iF hpc hh
  refine loop11 (Q := Q) (H := 376) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 39 = (((wIter (lemma71Nbr k) (digw c) i v : Fin (2 ^ k)) : ℕ) : ℤ) ∧
      F11 {9, 20, 33, 34, 39} ∅ (fun _ => False) (fun _ => False) s₀ s) ℓ 9 ?_ m i s hm ⟨i9, i39, iF⟩ hpc hh
  intro i s hi ⟨i9, i39, iF⟩ hpc hh
  set cur := wIter (lemma71Nbr k) (digw c) i v with hcur
  have hI : ∀ z, s.integerMemory z = s₀.integerMemory z := fun z => iF.2.2.2 z id
  obtain ⟨g1, g2, g3, -, -, -, g7, g8, g9, g10, g11, g12, _⟩ :=
    ws_step Q c0 Cb K Cp X3 hE (dig c i) (nbB + 16 * cur) (lemma71Nbr k cur (digw c i) : ℕ) s hpc hh
      ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
      (by rw [hI, (iF.1 35 (by decide)).trans h35, i9]; exact hD i hi)
      (by rw [hI, (iF.1 22 (by decide)).trans h22, i39]; exact (hN cur).1)
      (by rw [hI]; exact (hN cur).2 (digw c i))
      (by rw [i9, (iF.1 7 (by decide)).trans h7]; exact_mod_cast hi)
  refine ⟨9, le_rfl, g1, g2, g12, ?_, ?_, ?_⟩
  · rw [g3, i9]; push_cast; ring
  · rw [g7]; rfl
  · exact f11_trans iF ⟨fun y hy => g8 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy) (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
      fun y _ => by rw [g9], fun z _ => by rw [g10], fun z _ => by rw [g11]⟩

/-- The increment of the digit counter, `c ↦ c + 1` (`c < 16^ℓ`). -/
lemma wi_loop (ℓ c : ℕ) (hc : c < 16 ^ ℓ) (digB : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ)
    (h35 : s₀.core.ptrs 35 = digB) :
    ∀ m i s, i + m = ℓ → s.core.ptrs 9 = (i : ℤ) → (∀ j < i, dig c j = 15) →
      (∀ j : ℕ, j < i → s.integerMemory (digB + j) = 0) →
      (∀ j : ℕ, i ≤ j → j < ℓ → s.integerMemory (digB + j) = (dig c j : ℤ)) →
      F11 {9, 20, 33, 34} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ s →
      s.core.pc = 389 → s.halted = false →
      ∃ u, u ≤ 9 * m + 2 ∧ (run Q s detTape u).core.pc = 373 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ DigOK (run Q s detTape u) digB ℓ (c + 1) ∧
        F11 {9, 20, 33, 34} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ (run Q s detTape u) := by
  intro m
  induction m with
  | zero =>
    intro i s hm i9 h15 hz hrest iF hpc hh
    have hiℓ : i = ℓ := by omega
    subst hiℓ
    have hwrap := all15 c i hc h15
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, _⟩ := wi_exit Q c0 Cb K Cp X3 hE s hpc hh
      ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
      (by rw [(iF.1 7 (by decide)).trans h7, i9])
    refine ⟨2, by omega, g1, g2, g7, fun j hj => ?_, f11_trans iF ⟨fun y _ => by rw [g3], fun y _ => by rw [g4],
      fun z _ => by rw [g5], fun z _ => by rw [g6]⟩⟩
    rw [g6, hz j hj, hwrap, dig_pow i j hj]; rfl
  | succ m ih =>
    intro i s hm i9 h15 hz hrest iF hpc hh
    have hi : i < ℓ := by omega
    have q0 := (iF.1 0 (by decide)).trans h0
    have q1 := (iF.1 1 (by decide)).trans h1
    have q2 := (iF.1 2 (by decide)).trans h2
    have q35 := (iF.1 35 (by decide)).trans h35
    have fi : s.integerMemory (s.core.ptrs 35 + s.core.ptrs 9) = (dig c i : ℤ) := by
      rw [q35, i9]; exact hrest i le_rfl hi
    have hb0 : s.core.ptrs 9 < s.core.ptrs 7 := by rw [i9, (iF.1 7 (by decide)).trans h7]; exact_mod_cast hi
    have hdl := dig_lt c i
    rcases Nat.lt_or_ge (dig c i) 15 with hd | hd
    · -- no carry: done
      obtain ⟨g1, g2, -, -, -, g6, g7, g8, g9, g10, g11, _⟩ := wi_nocarry Q c0 Cb K Cp X3 hE (dig c i) s hpc hh
        q0 q1 q2 fi hb0 (by omega)
      obtain ⟨d1, d2, d3⟩ := dig_succ c i h15 hd
      refine ⟨9, by omega, g1, g2, g11, fun j hj => ?_, f11_trans iF ⟨fun y hy => g6 y
        (by rintro rfl; simp at hy) (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
        fun y _ => by rw [g7], fun z _ => by rw [g8], fun z hz' => g10 z (by
          rw [q35, i9]; rintro rfl; exact hz' ⟨by omega, by omega⟩)⟩⟩
      rcases lt_trichotomy j i with hji | rfl | hji
      · rw [g10 _ (by rw [q35, i9]; omega), hz j hji, d1 j hji]; rfl
      · rw [show digB + (j : ℤ) = s.core.ptrs 35 + s.core.ptrs 9 by rw [q35, i9], g9, d2]; push_cast; ring
      · rw [g10 _ (by rw [q35, i9]; omega), hrest j hji.le hj, d3 j hji]
    · -- carry
      have h15i : dig c i = 15 := by omega
      obtain ⟨g1, g2, g3, -, -, -, g7, g8, g9, g10, g11, g12, _⟩ := wi_carry Q c0 Cb K Cp X3 hE (dig c i) s hpc hh
        q0 q1 q2 fi hb0 (by omega)
      set s1 := run Q s detTape 9 with hs1
      have F1 : F11 {9, 20, 33, 34} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ s1 :=
        f11_trans iF ⟨fun y hy => g7 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
          (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), fun y _ => by rw [g8], fun z _ => by rw [g9],
          fun z hz' => g11 z (by rw [q35, i9]; rintro rfl; exact hz' ⟨by omega, by omega⟩)⟩
      obtain ⟨u, hu, b1, b2, b3, b4, bF⟩ := ih (i + 1) s1 (by omega) (by rw [g3, i9]; push_cast; ring)
        (fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl; exacts [h15 j hj, h15i])
        (fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [g11 _ (by rw [q35, i9]; omega), hz j hj]
          · rw [show digB + (j : ℤ) = s.core.ptrs 35 + s.core.ptrs 9 by rw [q35, i9], g10])
        (fun j hj hj' => by rw [g11 _ (by rw [q35, i9]; omega), hrest j (by omega) hj'])
        F1 g1 g2
      refine ⟨9 + u, by omega, ?_⟩
      rw [run_add, ← hs1]
      exact ⟨b1, b2, by rw [b3, g12]; ring, b4, bF⟩

/-- One counter value `c < 16^ℓ` of vertex `v`: walk, store, increment. -/
lemma ww_body (k ℓ : ℕ) (nbB digB wB : ℤ) (v : ℕ) (hv : v < 2 ^ k) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ)
    (h8 : s₀.core.ptrs 8 = ((16 ^ ℓ : ℕ) : ℤ)) (h22 : s₀.core.ptrs 22 = nbB + 16 * (2 ^ k : ℕ))
    (h23 : s₀.core.ptrs 23 = v) (h35 : s₀.core.ptrs 35 = digB) (hN : NbOK s₀ k nbB)
    (hsep1 : nbB + 17 * (2 ^ k : ℕ) ≤ digB) (hsep2 : digB + ℓ ≤ wB) (c : ℕ) (hc : c < 16 ^ ℓ) (s : State)
    (i38 : s.core.ptrs 38 = c) (i37 : s.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + c) (iD : DigOK s digB ℓ c)
    (iW : WCells s k ℓ wB (16 ^ ℓ) v hv c)
    (iF : F11 {9, 20, 33, 34, 37, 38, 39} ∅ (fun _ => False)
      (fun z => (digB ≤ z ∧ z < digB + ℓ) ∨ (wB + (v * 16 ^ ℓ : ℕ) ≤ z ∧ z < wB + (v * 16 ^ ℓ : ℕ) + (16 ^ ℓ : ℕ)))
      s₀ s) (hpc : s.core.pc = 373) (hh : s.halted = false) :
    ∃ u, u ≤ 10 + 18 * ℓ ∧ (run Q s detTape u).core.pc = 373 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      ((run Q s detTape u).core.ptrs 38 = ((c + 1 : ℕ) : ℤ) ∧
        (run Q s detTape u).core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + ((c + 1 : ℕ) : ℤ) ∧
        DigOK (run Q s detTape u) digB ℓ (c + 1) ∧ WCells (run Q s detTape u) k ℓ wB (16 ^ ℓ) v hv (c + 1) ∧
        F11 {9, 20, 33, 34, 37, 38, 39} ∅ (fun _ => False)
          (fun z => (digB ≤ z ∧ z < digB + ℓ) ∨ (wB + (v * 16 ^ ℓ : ℕ) ≤ z ∧ z < wB + (v * 16 ^ ℓ : ℕ) + (16 ^ ℓ : ℕ)))
          s₀ (run Q s detTape u)) := by
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ := ww_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2
    (by rw [i38, (iF.1 8 (by decide)).trans h8]; exact_mod_cast hc)
  set s1 := run Q s detTape 3 with hs1
  have hN1 : NbOK s1 k nbB := by
    have : ∀ z, s1.integerMemory z = s.integerMemory z := fun z => by rw [a8]
    intro w; obtain ⟨n1, n2⟩ := nbok_frame iF (fun z h => by rcases h with h | h <;> omega) hN w
    exact ⟨by rw [this, n1], fun o => by rw [this, n2 o]⟩
  have hD1 : DigOK s1 digB ℓ c := fun j hj => by rw [a8]; exact iD j hj
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ := ws_loop Q c0 Cb K Cp X3 hE k ℓ c nbB digB ⟨v, hv⟩ s1 ((a5 0 (by decide) (by decide)).trans q0)
    ((a5 1 (by decide) (by decide)).trans q1) ((a5 2 (by decide) (by decide)).trans q2)
    ((a5 7 (by decide) (by decide)).trans ((iF.1 7 (by decide)).trans h7))
    ((a5 22 (by decide) (by decide)).trans ((iF.1 22 (by decide)).trans h22))
    ((a5 35 (by decide) (by decide)).trans ((iF.1 35 (by decide)).trans h35)) hN1 hD1 ℓ 0 s1 (by omega)
    (by rw [a3]; simp) (by rw [a4, (iF.1 23 (by decide)).trans h23]; rfl) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have P21 : ∀ y, y ∉ ({9, 20, 33, 34, 39} : Finset ℕ) → s2.core.ptrs y = s1.core.ptrs y := bF.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, _⟩ := ws_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((P21 0 (by decide)).trans ((a5 0 (by decide) (by decide)).trans q0))
    ((P21 1 (by decide)).trans ((a5 1 (by decide) (by decide)).trans q1))
    ((P21 2 (by decide)).trans ((a5 2 (by decide) (by decide)).trans q2))
    (by rw [b4, P21 7 (by decide), a5 7 (by decide) (by decide), (iF.1 7 (by decide)).trans h7])
  set s3 := run Q s2 detTape 5 with hs3
  have e37 : s2.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + c := by
    rw [P21 37 (by decide), a5 37 (by decide) (by decide), i37]
  have I3 : ∀ z, z ≠ wB + (v * 16 ^ ℓ : ℕ) + c → s3.integerMemory z = s.integerMemory z := fun z hz => by
    rw [c10 z (by rw [e37]; exact hz), bF.2.2.2 z id, a8]
  have hpos : ((v * 16 ^ ℓ : ℕ) : ℤ) ≥ 0 := by positivity
  obtain ⟨u4, hu4, d1, d2, d3, d4, dF⟩ := wi_loop Q c0 Cb K Cp X3 hE ℓ c hc digB s3
    ((c6 0 (by decide) (by decide) (by decide)).trans ((P21 0 (by decide)).trans ((a5 0 (by decide) (by decide)).trans q0)))
    ((c6 1 (by decide) (by decide) (by decide)).trans ((P21 1 (by decide)).trans ((a5 1 (by decide) (by decide)).trans q1)))
    ((c6 2 (by decide) (by decide) (by decide)).trans ((P21 2 (by decide)).trans ((a5 2 (by decide) (by decide)).trans q2)))
    ((c6 7 (by decide) (by decide) (by decide)).trans ((P21 7 (by decide)).trans
      ((a5 7 (by decide) (by decide)).trans ((iF.1 7 (by decide)).trans h7))))
    ((c6 35 (by decide) (by decide) (by decide)).trans ((P21 35 (by decide)).trans
      ((a5 35 (by decide) (by decide)).trans ((iF.1 35 (by decide)).trans h35))))
    ℓ 0 s3 (by omega) (by rw [c3]; simp) (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun j _ hj => by rw [I3 _ (by omega)]; exact iD j hj)
    (f11_refl _ _ _ _ _) c1 c2
  set s4 := run Q s3 detTape u4 with hs4
  have P43 : ∀ y, y ∉ ({9, 20, 33, 34} : Finset ℕ) → s4.core.ptrs y = s3.core.ptrs y := dF.1
  have I43 : ∀ z, ¬ (digB ≤ z ∧ z < digB + ℓ) → s4.integerMemory z = s3.integerMemory z := dF.2.2.2
  refine ⟨3 + u2 + 5 + u4, by omega, ?_⟩
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4]
  refine ⟨d1, d2, by rw [d3, c11, b3, a9]; ring, ?_, ?_, d4, ?_, ?_⟩
  · rw [P43 38 (by decide), c5, P21 38 (by decide), a5 38 (by decide) (by decide), i38]; push_cast; ring
  · rw [P43 37 (by decide), c4, e37]; push_cast; ring
  · intro c' hc'
    rw [I43 _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
    · rw [I3 _ (by omega)]; exact iW c' hc'
    · rw [← e37, c9, b5]
  · refine f11_trans iF ⟨fun y hy => ?_, fun y _ => ?_, fun z _ => ?_, fun z hz => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      obtain ⟨y9, y20, y33, y34, y37, y38, y39⟩ := hy
      rw [P43 y (by simp [y9, y20, y33, y34]), c6 y y9 y37 y38, P21 y (by simp [y9, y20, y33, y34, y39]),
        a5 y y9 y39]
    · rw [dF.2.1 y (by simp), c7, bF.2.1 y (by simp), a6]
    · rw [dF.2.2.1 z id, c8, bF.2.2.1 z id, a7]
    · rw [I43 z (fun h => hz (Or.inl h)), I3 z (by rintro rfl; apply hz; right; constructor <;> omega)]

/-- The counter loop of vertex `v`: `c = 0, …, 16^ℓ - 1`. -/
lemma ww_loop (k ℓ : ℕ) (nbB digB wB : ℤ) (v : ℕ) (hv : v < 2 ^ k) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ)
    (h8 : s₀.core.ptrs 8 = ((16 ^ ℓ : ℕ) : ℤ)) (h22 : s₀.core.ptrs 22 = nbB + 16 * (2 ^ k : ℕ))
    (h23 : s₀.core.ptrs 23 = v) (h35 : s₀.core.ptrs 35 = digB) (hN : NbOK s₀ k nbB)
    (hsep1 : nbB + 17 * (2 ^ k : ℕ) ≤ digB) (hsep2 : digB + ℓ ≤ wB) :
    ∀ (m c : ℕ) (s : State), c + m = 16 ^ ℓ → s.core.ptrs 38 = (c : ℤ) → s.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + (c : ℤ) →
      DigOK s digB ℓ c → WCells s k ℓ wB (16 ^ ℓ) v hv c →
      F11 {9, 20, 33, 34, 37, 38, 39} ∅ (fun _ => False)
        (fun z => (digB ≤ z ∧ z < digB + ℓ) ∨ (wB + (v * 16 ^ ℓ : ℕ) ≤ z ∧ z < wB + (v * 16 ^ ℓ : ℕ) + (16 ^ ℓ : ℕ)))
        s₀ s → s.core.pc = 373 → s.halted = false →
      ∃ u, u ≤ m * (10 + 18 * ℓ) ∧ (run Q s detTape u).core.pc = 373 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 38 = ((16 ^ ℓ : ℕ) : ℤ) ∧
          (run Q s detTape u).core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + ((16 ^ ℓ : ℕ) : ℤ) ∧
          DigOK (run Q s detTape u) digB ℓ (16 ^ ℓ) ∧ WCells (run Q s detTape u) k ℓ wB (16 ^ ℓ) v hv (16 ^ ℓ) ∧
          F11 {9, 20, 33, 34, 37, 38, 39} ∅ (fun _ => False)
            (fun z => (digB ≤ z ∧ z < digB + ℓ) ∨ (wB + (v * 16 ^ ℓ : ℕ) ≤ z ∧ z < wB + (v * 16 ^ ℓ : ℕ) + (16 ^ ℓ : ℕ)))
            s₀ (run Q s detTape u)) := by
  intro m c s hm i38 i37 iD iW iF hpc hh
  exact loop11 (Q := Q) (H := 373) (fun (c : ℕ) (s : State) => s.core.ptrs 38 = (c : ℤ) ∧
      s.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) + (c : ℤ) ∧ DigOK s digB ℓ c ∧ WCells s k ℓ wB (16 ^ ℓ) v hv c ∧
      F11 {9, 20, 33, 34, 37, 38, 39} ∅ (fun _ => False)
        (fun z => (digB ≤ z ∧ z < digB + ℓ) ∨ (wB + (v * 16 ^ ℓ : ℕ) ≤ z ∧ z < wB + (v * 16 ^ ℓ : ℕ) + (16 ^ ℓ : ℕ)))
        s₀ s) (16 ^ ℓ) (10 + 18 * ℓ)
    (fun c s hc ⟨i38, i37, iD, iW, iF⟩ hpc hh => by
      obtain ⟨u, hu, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ww_body Q c0 Cb K Cp X3 hE k ℓ nbB digB wB v hv s₀ h0 h1 h2
        h7 h8 h22 h23 h35 hN hsep1 hsep2 c hc s i38 i37 iD iW iF hpc hh
      exact ⟨u, hu, b1, b2, b3, b4, b5, b6, b7, b8⟩)
    m c s hm ⟨i38, i37, iD, iW, iF⟩ hpc hh

/-- Zero the digit cells. -/
lemma wz_loop (ℓ : ℕ) (digB : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h7 : s₀.core.ptrs 7 = ℓ) (h35 : s₀.core.ptrs 35 = digB) :
    ∀ m i s, i + m = ℓ → s.core.ptrs 9 = (i : ℤ) → (∀ j : ℕ, j < i → s.integerMemory (digB + j) = 0) →
      F11 {9, 20} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ s → s.core.pc = 367 →
      s.halted = false →
      ∃ u, u ≤ m * 5 ∧ (run Q s detTape u).core.pc = 367 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (ℓ : ℤ) ∧
          (∀ j : ℕ, j < ℓ → (run Q s detTape u).integerMemory (digB + j) = 0) ∧
          F11 {9, 20} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 iZ iF hpc hh
  refine loop11 (Q := Q) (H := 367) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      (∀ j : ℕ, j < i → s.integerMemory (digB + j) = 0) ∧
      F11 {9, 20} ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < digB + ℓ) s₀ s) ℓ 5 ?_ m i s hm ⟨i9, iZ, iF⟩ hpc hh
  intro i s hi ⟨i9, iZ, iF⟩ hpc hh
  have q35 := (iF.1 35 (by decide)).trans h35
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := wz_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 7 (by decide)).trans h7]; exact_mod_cast hi)
  refine ⟨5, le_rfl, g1, g2, g10, by rw [g3, i9]; push_cast; ring, fun j hj => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [g9 _ (by rw [q35, i9]; omega), iZ j hj]
    · rw [show digB + (j : ℤ) = s.core.ptrs 35 + s.core.ptrs 9 by rw [q35, i9], g8]
  · exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
      fun y _ => by rw [g6], fun z _ => by rw [g7], fun z hz => g9 z (by
        rw [q35, i9]; rintro rfl; exact hz ⟨by omega, by omega⟩)⟩

lemma wv_body (k ℓ : ℕ) (nbB digB wB : ℤ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h5 : s₀.core.ptrs 5 = ((2 ^ k : ℕ) : ℤ))
    (h7 : s₀.core.ptrs 7 = ℓ) (h8 : s₀.core.ptrs 8 = ((16 ^ ℓ : ℕ) : ℤ))
    (h22 : s₀.core.ptrs 22 = nbB + 16 * (2 ^ k : ℕ)) (h35 : s₀.core.ptrs 35 = digB) (hN : NbOK s₀ k nbB)
    (hsep1 : nbB + 17 * (2 ^ k : ℕ) ≤ digB) (hsep2 : digB + ℓ ≤ wB) (v : ℕ) (hv : v < 2 ^ k) (s : State)
    (i23 : s.core.ptrs 23 = v) (i37 : s.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ)) (iA : AllW s k ℓ wB v)
    (iF : F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s₀ s)
    (hpc : s.core.pc = 365) (hh : s.halted = false) :
    ∃ u, u ≤ 9 + 5 * ℓ + 16 ^ ℓ * (10 + 18 * ℓ) ∧ (run Q s detTape u).core.pc = 365 ∧
      (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
      ((run Q s detTape u).core.ptrs 23 = ((v + 1 : ℕ) : ℤ) ∧
        (run Q s detTape u).core.ptrs 37 = wB + ((v + 1) * 16 ^ ℓ : ℕ) ∧ AllW (run Q s detTape u) k ℓ wB (v + 1) ∧
        F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s₀ (run Q s detTape u)) := by
  have hW : (v + 1) * 16 ^ ℓ ≤ 2 ^ k * 16 ^ ℓ := Nat.mul_le_mul_right _ hv
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := wv_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2
    (by rw [i23, (iF.1 5 (by decide)).trans h5]; exact_mod_cast hv)
  set s1 := run Q s detTape 2 with hs1
  have F1 : F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s₀ s1 :=
    f11_trans iF ⟨fun y hy => a4 y (by rintro rfl; simp at hy), fun y _ => by rw [a5], fun z _ => by rw [a6],
      fun z _ => by rw [a7]⟩
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bF⟩ := wz_loop Q c0 Cb K Cp X3 hE ℓ digB s1
    ((F1.1 0 (by decide)).trans h0) ((F1.1 1 (by decide)).trans h1) ((F1.1 2 (by decide)).trans h2)
    ((F1.1 7 (by decide)).trans h7) ((F1.1 35 (by decide)).trans h35) ℓ 0 s1 (by omega) (by rw [a3]; simp)
    (fun j hj => absurd hj (by omega)) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have F2 : F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s₀ s2 :=
    f11_trans F1 (f11_mono bF (by decide) (subset_refl _) (fun _ h => h) (fun z h => ⟨h.1, by
      have : ((v * 16 ^ ℓ : ℕ) : ℤ) ≥ 0 := by positivity
      omega⟩))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ := wz_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((F2.1 0 (by decide)).trans h0) ((F2.1 1 (by decide)).trans h1) ((F2.1 2 (by decide)).trans h2)
    (by rw [b4, (F2.1 7 (by decide)).trans h7])
  set s3 := run Q s2 detTape 2 with hs3
  have F3 : F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s₀ s3 :=
    f11_trans F2 ⟨fun y hy => c4 y (by rintro rfl; simp at hy), fun y _ => by rw [c5], fun z _ => by rw [c6],
      fun z _ => by rw [c7]⟩
  have hN3 : NbOK s3 k nbB := nbok_frame F3 (fun z h => by omega) hN
  have hpos : ((v * 16 ^ ℓ : ℕ) : ℤ) ≥ 0 := by positivity
  obtain ⟨u4, hu4, d1, d2, d3, d4, d5, d6, d7, dF⟩ := ww_loop Q c0 Cb K Cp X3 hE k ℓ nbB digB wB v hv s3
    ((F3.1 0 (by decide)).trans h0) ((F3.1 1 (by decide)).trans h1) ((F3.1 2 (by decide)).trans h2)
    ((F3.1 7 (by decide)).trans h7) ((F3.1 8 (by decide)).trans h8) ((F3.1 22 (by decide)).trans h22)
    (by rw [c4 23 (by decide), bF.1 23 (by decide), a4 23 (by decide), i23])
    ((F3.1 35 (by decide)).trans h35) hN3 hsep1 hsep2 (16 ^ ℓ) 0 s3 (by omega) (by rw [c3]; simp)
    (by rw [c4 37 (by decide), bF.1 37 (by decide), a4 37 (by decide), i37]; simp)
    (fun j hj => by rw [c7, b5 j hj, dig_zero]; rfl) (fun c' hc' => absurd hc' (by omega))
    (f11_refl _ _ _ _ _) c1 c2
  set s4 := run Q s3 detTape u4 with hs4
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, _⟩ := ww_exit Q c0 Cb K Cp X3 hE s4 d1 d2
    ((dF.1 0 (by decide)).trans ((F3.1 0 (by decide)).trans h0))
    ((dF.1 1 (by decide)).trans ((F3.1 1 (by decide)).trans h1))
    ((dF.1 2 (by decide)).trans ((F3.1 2 (by decide)).trans h2))
    (by rw [d4, (dF.1 8 (by decide)).trans ((F3.1 8 (by decide)).trans h8)])
  set s5 := run Q s4 detTape 3 with hs5
  refine ⟨2 + u2 + 2 + u4 + 3, ?_, ?_⟩
  · have := hu4; generalize 16 ^ ℓ * (10 + 18 * ℓ) = X at this ⊢; omega
  rw [run_add, run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5]
  refine ⟨e1, e2, by rw [e8, d3, c8, b3, a8]; ring, ?_, ?_, ?_, ?_⟩
  · rw [e3, dF.1 23 (by decide), c4 23 (by decide), bF.1 23 (by decide), a4 23 (by decide), i23]; push_cast; ring
  · rw [e4 37 (by decide), d5]; push_cast; ring
  · intro v' hv' hvv c' hc'
    rw [e7]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hvv with hvv | rfl
    · have hlt : v' * 16 ^ ℓ + c' < v * 16 ^ ℓ := by
        have : v' + 1 ≤ v := hvv
        calc v' * 16 ^ ℓ + c' < v' * 16 ^ ℓ + 16 ^ ℓ := by omega
          _ = (v' + 1) * 16 ^ ℓ := by ring
          _ ≤ v * 16 ^ ℓ := Nat.mul_le_mul_right _ this
      have hz : ((v' * 16 ^ ℓ : ℕ) : ℤ) + c' < (v * 16 ^ ℓ : ℕ) := by exact_mod_cast hlt
      rw [dF.2.2.2 _ (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega), c7, bF.2.2.2 _ (by rintro ⟨h1, h2⟩; omega), a7]
      exact iA v' hv' hvv c' hc'
    · exact d7 c' hc'
  · refine f11_trans F3 (f11_trans (f11_mono dF (by decide) (subset_refl _) (fun _ h => h) (fun z h => ?_))
      ⟨fun y hy => e4 y (by rintro rfl; simp at hy), fun y _ => by rw [e5], fun z _ => by rw [e6],
        fun z _ => by rw [e7]⟩)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by omega⟩
    · refine ⟨by omega, ?_⟩
      have h3 : (((v + 1) * 16 ^ ℓ : ℕ) : ℤ) ≤ ((2 ^ k * 16 ^ ℓ : ℕ) : ℤ) := by exact_mod_cast hW
      have h4 : ((v * 16 ^ ℓ : ℕ) : ℤ) + ((16 ^ ℓ : ℕ) : ℤ) = (((v + 1) * 16 ^ ℓ : ℕ) : ℤ) := by push_cast; ring
      linarith

/-- **Phase A4.** From instruction 365 (after phase A3) to 408: the walk table of all `2^k` vertices. -/
lemma phaseA4 (k ℓ : ℕ) (nbB digB wB : ℤ) (s : State) (hpc : s.core.pc = 365) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2)
    (h5 : s.core.ptrs 5 = ((2 ^ k : ℕ) : ℤ)) (h7 : s.core.ptrs 7 = ℓ) (h8 : s.core.ptrs 8 = ((16 ^ ℓ : ℕ) : ℤ))
    (h22 : s.core.ptrs 22 = nbB + 16 * (2 ^ k : ℕ)) (h23 : s.core.ptrs 23 = 0) (h35 : s.core.ptrs 35 = digB)
    (h37 : s.core.ptrs 37 = wB) (hN : NbOK s k nbB) (hsep1 : nbB + 17 * (2 ^ k : ℕ) ≤ digB)
    (hsep2 : digB + ℓ ≤ wB) :
    ∃ u, u ≤ 6 + 2 ^ k * (9 + 5 * ℓ + 16 ^ ℓ * (10 + 18 * ℓ)) ∧ (run Q s detTape u).core.pc = 408 ∧
      (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 14 = wB + (2 ^ k * 16 ^ ℓ : ℕ) + ((2 ^ k : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 40 = wB + (2 ^ k * 16 ^ ℓ : ℕ) ∧ (run Q s detTape u).core.ptrs 41 = 1 ∧
      AllW (run Q s detTape u) k ℓ wB (2 ^ k) ∧
      F11 {9, 14, 20, 23, 33, 34, 37, 38, 39, 40, 41} ∅ (fun _ => False)
        (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aA, aF⟩ := loop11 (Q := Q) (H := 365)
    (fun (v : ℕ) (st : State) => st.core.ptrs 23 = (v : ℤ) ∧ st.core.ptrs 37 = wB + (v * 16 ^ ℓ : ℕ) ∧
      AllW st k ℓ wB v ∧ F11 WVp ∅ (fun _ => False) (fun z => digB ≤ z ∧ z < wB + (2 ^ k * 16 ^ ℓ : ℕ)) s st)
    (2 ^ k) (9 + 5 * ℓ + 16 ^ ℓ * (10 + 18 * ℓ))
    (fun v st hv ⟨i23, i37, iA, iF⟩ hpc hh => wv_body Q c0 Cb K Cp X3 hE k ℓ nbB digB wB s h0 h1 h2 h5 h7 h8 h22
      h35 hN hsep1 hsep2 v hv st i23 i37 iA iF hpc hh)
    (2 ^ k) 0 s (by omega) ⟨by rw [h23]; simp, by rw [h37]; simp, fun v' _ h => absurd h (by omega),
      f11_refl _ _ _ _ _⟩ hpc hh
  set s1 := run Q s detTape u1 with hs1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := wv_exit Q c0 Cb K Cp X3 hE s1 a1 a2
    ((aF.1 0 (by decide)).trans h0) ((aF.1 1 (by decide)).trans h1) ((aF.1 2 (by decide)).trans h2)
    (by rw [a4, (aF.1 5 (by decide)).trans h5])
  refine ⟨u1 + 6, ?_, ?_⟩
  · have := hu1; generalize 9 + 5 * ℓ + 16 ^ ℓ * (10 + 18 * ℓ) = X at this ⊢; linarith only [this]
  rw [run_add, ← hs1]
  refine ⟨b1, b2, by rw [b11, a3]; ring, b3, by rw [b4, a5, (aF.1 5 (by decide)).trans h5], by rw [b5, a5], b6,
    fun v' hv' hvv c' hc' => by rw [b10]; exact aA v' hv' hvv c' hc', ?_⟩
  refine f11_trans (f11_mono aF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
    ⟨fun y hy => b7 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy), fun y _ => by rw [b8], fun z _ => by rw [b9], fun z _ => by rw [b10]⟩

end DetANN.Thm11

-- ===== T11_PreA =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma pow_half_split (k : ℕ) : 2 ^ k = 2 ^ (k / 2) * 2 ^ (k / 2) * (k % 2 + 1) := by
  have h : k = k / 2 + k / 2 + k % 2 := by omega
  calc 2 ^ k = 2 ^ (k / 2 + k / 2 + k % 2) := congrArg (2 ^ ·) h
    _ = 2 ^ (k / 2) * 2 ^ (k / 2) * 2 ^ (k % 2) := by rw [pow_add, pow_add]
    _ = _ := by rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;> rw [h2] <;> norm_num

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 2000000 in
/-- **Phases A1–A4.** -/
lemma outer_pre_tables (n d : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (s : State) (hpc : s.core.pc = 0)
    (hh : s.halted = false) (hp0 : s.core.ptrs 0 = 0) (hi0 : s.integerMemory 0 = n)
    (hi1 : s.integerMemory 1 = d) (hm0 : s.core.mem 0 = ε) :
    ∃ (u : ℕ) (wB : ℤ), u ≤ 60 + 11 * Nat.clog 2 d + 12 * walkLen ε +
        (18 + 6 * n + 2 ^ (Nat.clog 2 d / 2) * (4 * 2 ^ (Nat.clog 2 d / 2) + 14) + 4 * 2 ^ Nat.clog 2 d) +
        (6 + 2 ^ (Nat.clog 2 d / 2) * (5 + 2 ^ (Nat.clog 2 d / 2) * (5 + (Nat.clog 2 d % 2 + 1) * 420))) +
        (6 + 2 ^ Nat.clog 2 d * (9 + 5 * walkLen ε + 16 ^ walkLen ε * (10 + 18 * walkLen ε))) ∧
      (run Q s detTape u).core.pc = 408 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 0 = 0 ∧ (run Q s detTape u).core.ptrs 1 = 1 ∧
      (run Q s detTape u).core.ptrs 2 = 2 ∧ (run Q s detTape u).core.ptrs 3 = n ∧
      (run Q s detTape u).core.ptrs 4 = d ∧ (run Q s detTape u).core.ptrs 5 = ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 6 = Nat.clog 2 d ∧ (run Q s detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q s detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 14 =
        wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ) + ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 15 = 64 ∧ (run Q s detTape u).core.ptrs 36 = wB ∧
      (run Q s detTape u).core.ptrs 40 = wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 41 = 1 ∧
      (run Q s detTape u).core.regs 0 = ε ∧ (run Q s detTape u).core.regs 2 = ε * ε * (1 / 1000000) ∧
      (run Q s detTape u).core.regs 4 = ε * (1 / 100) ∧
      (∀ i : ℕ, i < n → (run Q s detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      AllW (run Q s detTape u) (Nat.clog 2 d) (walkLen ε) wB (2 ^ Nat.clog 2 d) ∧
      64 + (n : ℤ) ≤ wB ∧
      (∀ y, y ∉ Finset.Icc 1 49 → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y ∉ Finset.range 9 → (run Q s detTape u).core.regs y = s.core.regs y) ∧
      (run Q s detTape u).core.mem = s.core.mem ∧
      (∀ z, ¬ (64 ≤ z ∧ z < wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ)) →
        (run Q s detTape u).integerMemory z = s.integerMemory z) := by
  set k := Nat.clog 2 d with hk
  set ℓ := walkLen ε with hℓ
  set M := 2 ^ (k / 2) with hM
  set Sv := k % 2 + 1 with hSv
  have hdp : 2 ^ k = M * M * Sv := pow_half_split k
  have hSv12 : Sv = 1 ∨ Sv = 2 := by omega
  -- A1
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    ar0, ar1, ar2, ar4, aF⟩ := phaseA1 Q c0 Cb K Cp X3 hE n d hn ε hε s hpc hh hp0 hi0 hi1 hm0
  set s1 := run Q s detTape u1 with hs1
  -- A2
  obtain ⟨u2, hu2, b1, b2, b3, b14, b17, b18, b19, b21, b22, b23, b24, bRB, bVT, bF⟩ :=
    phaseA2 Q c0 Cb K Cp X3 hE n d (2 ^ k) M Sv s1 a1 a2 a4 a5 a6 a7 a8 (by rw [a9] <;> push_cast <;> ring) a13
    (by rw [a15]; simp [hM, hk]) (by rw [a16]) a17 a18 a19
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ∉ ({9, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24} : Finset ℕ) → s2.core.ptrs y = s1.core.ptrs y := bF.1
  -- A3
  set nbB : ℤ := n + 64 + 2 * M with hnbB
  obtain ⟨u3, hu3, c1, c2, c3, c14, c23, c35, c36, c37, cN, cF⟩ := phaseA3 Q c0 Cb K Cp X3 hE Sv hSv12 M (2 ^ k) ℓ
    hdp (n + 64) nbB (by rw [hnbB]) s2 b1 b2 ((p2 0 (by decide)).trans a4) ((p2 1 (by decide)).trans a5)
    ((p2 2 (by decide)).trans a6) ((p2 7 (by decide)).trans a11) ((p2 11 (by decide)).trans (by rw [a15]; simp [hM, hk]))
    ((p2 13 (by decide)).trans (by rw [a16])) (by rw [b14] <;> push_cast <;> ring) b17
    (by rw [b18]) b19 (by rw [b22] <;> push_cast <;> ring) b23 (by rw [b24])
    (fun j hj => by
      have := bVT j hj
      exact ⟨by rw [this.1] <;> push_cast <;> ring, by rw [show (n : ℤ) + 64 + M + j = n + 64 + M + j by ring, this.2]⟩)
  set s3 := run Q s2 detTape u3 with hs3
  have p3 : ∀ y, y ∉ ({14, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37} : Finset ℕ) →
      s3.core.ptrs y = s2.core.ptrs y := cF.1
  set digB : ℤ := nbB + 17 * (2 ^ k : ℕ) with hdigB
  set wB : ℤ := digB + ℓ with hwB
  have hN : NbOK s3 k nbB := fun v => by
    have := nbr_table k nbB s3 (by rw [hM, hSv] at cN; exact cN) v
    exact this
  -- A4
  obtain ⟨u4, hu4, d1, d2, d3, d9, d14, d40, d41, dW, dF⟩ := phaseA4 Q c0 Cb K Cp X3 hE k ℓ nbB digB wB s3 c1 c2
    ((p3 0 (by decide)).trans ((p2 0 (by decide)).trans a4)) ((p3 1 (by decide)).trans ((p2 1 (by decide)).trans a5))
    ((p3 2 (by decide)).trans ((p2 2 (by decide)).trans a6))
    ((p3 5 (by decide)).trans ((p2 5 (by decide)).trans (by rw [a9] <;> push_cast <;> ring)))
    ((p3 7 (by decide)).trans ((p2 7 (by decide)).trans a11))
    ((p3 8 (by decide)).trans ((p2 8 (by decide)).trans (by rw [a12] <;> push_cast <;> ring)))
    ((p3 22 (by decide)).trans (by rw [b22] <;> push_cast <;> ring)) c23 (by rw [c35]) (by rw [c37]) hN
    (by rw [hdigB]) (by rw [hwB])
  set s4 := run Q s3 detTape u4 with hs4
  have p4 : ∀ y, y ∉ ({9, 14, 20, 23, 33, 34, 37, 38, 39, 40, 41} : Finset ℕ) → s4.core.ptrs y = s3.core.ptrs y :=
    dF.1
  -- values through the frames
  have P41 : ∀ y, y ∉ Finset.Icc 1 49 → s4.core.ptrs y = s.core.ptrs y := fun y hy => by
    have hy' : ¬ (1 ≤ y ∧ y ≤ 49) := by simpa using hy
    rw [p4 y (by simp; omega), p3 y (by simp; omega), p2 y (by simp; omega), aF.1 y (by simp at hy ⊢; omega)]
  have v : ∀ y, y ∉ ({9, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
      37, 38, 39, 40, 41} : Finset ℕ) → s4.core.ptrs y = s1.core.ptrs y := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [p4 y (by simp; omega), p3 y (by simp; omega), p2 y (by simp; omega)]
  have hnb : (64 : ℤ) + n ≤ wB := by
    have : (0 : ℤ) ≤ 2 * M := by positivity
    have : (0 : ℤ) ≤ 17 * ((2 ^ k : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ℓ := by positivity
    rw [hwB, hdigB, hnbB]; linarith
  refine ⟨u1 + u2 + u3 + u4, wB, by linarith only [hu1, hu2, hu3, hu4], ?_⟩
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4]
  refine ⟨d1, d2, by rw [d3, c3, b3, a3]; ring, by rw [v 0 (by decide), a4], by rw [v 1 (by decide), a5],
    by rw [v 2 (by decide), a6], by rw [v 3 (by decide), a7], by rw [v 4 (by decide), a8],
    by rw [v 5 (by decide), a9]; push_cast; ring, by rw [v 6 (by decide), a10], by rw [v 7 (by decide), a11],
    by rw [v 8 (by decide), a12]; push_cast; ring, d9, by rw [d14], by rw [v 15 (by decide), a18],
    by rw [p4 36 (by decide), c36], d40, d41, ?_, ?_, ?_, fun i hi => ?_, dW, hnb, P41, fun y hy => ?_, ?_, fun z hz => ?_⟩
  · rw [dF.2.1 0 (by simp), cF.2.1 0 (by simp), bF.2.1 0 (by simp), ar0]
  · rw [dF.2.1 2 (by simp), cF.2.1 2 (by simp), bF.2.1 2 (by simp), ar2]
  · rw [dF.2.1 4 (by simp), cF.2.1 4 (by simp), bF.2.1 4 (by simp), ar4]
  · have hiz : (64 : ℤ) + i < n + 64 + 2 * M := by
      have : (i : ℤ) < n := by exact_mod_cast hi
      have : (0 : ℤ) ≤ 2 * M := by positivity
      linarith
    have h1' : ¬ (nbB ≤ 64 + (i : ℤ) ∧ 64 + (i : ℤ) < nbB + 17 * (2 ^ k : ℕ)) := by
      rintro ⟨h, -⟩; rw [hnbB] at h; linarith
    have h2' : ¬ (digB ≤ 64 + (i : ℤ) ∧ 64 + (i : ℤ) < wB + ((2 ^ k * 16 ^ ℓ : ℕ) : ℤ)) := by
      rintro ⟨h, -⟩
      have : (0 : ℤ) ≤ 17 * ((2 ^ k : ℕ) : ℤ) := by positivity
      rw [hdigB, hnbB] at h; linarith
    rw [dF.2.2.2 _ h2', cF.2.2.2 _ (by push_cast at h1' ⊢; exact h1')]
    have := bRB i hi
    rw [show (64 : ℤ) + i = 64 + (i : ℕ) by rfl]; exact this
  · rw [dF.2.1 y (by simp), cF.2.1 y (by simp), bF.2.1 y (by simp), aF.2.1 y hy]
  · funext z; rw [dF.2.2.1 z id, cF.2.2.1 z id, bF.2.2.1 z id, aF.2.2.1 z id]
  · have h64 : ¬ (64 ≤ z ∧ z < n + 64 + 2 * M) := fun ⟨h1, h2⟩ => hz ⟨h1, by
      have : (0 : ℤ) ≤ 17 * ((2 ^ k : ℕ) : ℤ) := by positivity
      have : (0 : ℤ) ≤ ((2 ^ k * 16 ^ ℓ : ℕ) : ℤ) := by positivity
      have : (0 : ℤ) ≤ ℓ := by positivity
      rw [hwB, hdigB, hnbB]; linarith⟩
    have hnbz : ¬ (nbB ≤ z ∧ z < nbB + 17 * (2 ^ k : ℕ)) := fun ⟨h1, h2⟩ => hz ⟨by
      have : (0 : ℤ) ≤ 2 * M := by positivity
      rw [hnbB] at h1; linarith, by
      have : (0 : ℤ) ≤ ((2 ^ k * 16 ^ ℓ : ℕ) : ℤ) := by positivity
      have : (0 : ℤ) ≤ ℓ := by positivity
      have : (0 : ℤ) ≤ (2 : ℤ) ^ k * 16 ^ ℓ := by positivity
      rw [hwB, hdigB]; push_cast at h2 ⊢; linarith⟩
    have hdz : ¬ (digB ≤ z ∧ z < wB + ((2 ^ k * 16 ^ ℓ : ℕ) : ℤ)) := fun ⟨h1, h2⟩ => hz ⟨by
      have : (0 : ℤ) ≤ 2 * M := by positivity
      have : (0 : ℤ) ≤ 17 * ((2 ^ k : ℕ) : ℤ) := by positivity
      rw [hdigB, hnbB] at h1; linarith, h2⟩
    rw [dF.2.2.2 z hdz, cF.2.2.2 z (by push_cast at hnbz ⊢; exact hnbz), bF.2.2.2 z h64, aF.2.2.2 z id]

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_tables := @DetANN.Thm11.outer_pre_tables
