-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_stage_ar
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:39:53.381118+00:00
-- url     : https://prove2.me/submissions/a93c79b2-eabf-47a4-aca7-c29534fcf05a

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
import Theorems.hex_65.hex_c6.Thm_DetANN_Supplement_Thm32_reps_spec
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_6c.hex_bb.Thm_PNormRegLib_bounded_run
import Theorems.hex_d8.hex_a0.Thm_PNormRegLib_sim_exec
import Theorems.hex_e9.hex_b1.Thm_PNormRegLib_sim_halt
import Theorems.hex_13.hex_7e.Thm_PNormRegLib_run_mem_outside
import Theorems.hex_e1.hex_37.Thm_DetANN_Supplement_Thm32_pre_run_padded
import Theorems.hex_c9.hex_89.Thm_DetANN_Thm11_outer_pre_phase_a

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

end DetANN.HPIM.QP

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  rw [run_add, run_succ, run_zero]

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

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

lemma len_opre6 (c0 Cb K Cp X3 : ℕ) : (opre6 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre7 (c0 Cb K Cp X3 : ℕ) : (opre7 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre8 (c0 Cb K Cp X3 : ℕ) : (opre8 c0 Cb K Cp X3).length = 5 := rfl

lemma emb_pre (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0)) 485 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, Nat.zero_add, Nat.reduceAdd] using h2

end DetANN.Thm11

-- ===== T32_DedupMath =====
namespace DetANN.Supplement.Thm32

variable {d : ℕ}

lemma ddStep_mem {l : List (EuclideanSpace ℝ (Fin d))} {v w : EuclideanSpace ℝ (Fin d)} :
    w ∈ ddStep l v ↔ w ∈ l ∨ w = v := by
  unfold ddStep
  split_ifs with h
  · constructor
    · intro hw; exact Or.inl hw
    · rintro (hw | rfl); exact hw; exact h
  · simp [List.mem_append]

lemma ddStep_nodup {l : List (EuclideanSpace ℝ (Fin d))} (hl : l.Nodup) (v : EuclideanSpace ℝ (Fin d)) :
    (ddStep l v).Nodup := by
  unfold ddStep
  split_ifs with h
  · exact hl
  · exact List.nodup_append.2 ⟨hl, List.nodup_singleton v, by
      intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact h ha⟩

lemma ddStep_length_le (l : List (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    l.length ≤ (ddStep l v).length ∧ (ddStep l v).length ≤ l.length + 1 := by
  unfold ddStep; split_ifs <;> simp

lemma ddJ_mem (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ∀ (kk j : ℕ) (l : List (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
      w ∈ ddJ x i j kk l ↔ w ∈ l ∨ ∃ j', j ≤ j' ∧ j' < j + kk ∧ w = x i - x j' := by
  intro kk
  induction kk with
  | zero => intro j l w; simp only [ddJ]; constructor; exact Or.inl; rintro (h | ⟨_, h1, h2, _⟩); exact h; omega
  | succ kk ih =>
    intro j l w
    simp only [ddJ]
    rw [ih, ddStep_mem]
    constructor
    · rintro ((h | h) | ⟨j', h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, le_rfl, by omega, h⟩
      · exact Or.inr ⟨j', by omega, by omega, h3⟩
    · rintro (h | ⟨j', h1, h2, h3⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨j', by omega, by omega, h3⟩

lemma ddI_mem (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ (kk i : ℕ) (l : List (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
      w ∈ ddI x n i kk l ↔
        w ∈ l ∨ ∃ i' j', i ≤ i' ∧ i' < i + kk ∧ i' < j' ∧ j' < n ∧ w = x i' - x j' := by
  intro kk
  induction kk with
  | zero =>
    intro i l w; simp only [ddI]
    constructor; exact Or.inl; rintro (h | ⟨_, _, h1, h2, _⟩); exact h; omega
  | succ kk ih =>
    intro i l w
    simp only [ddI]
    rw [ih, ddJ_mem]
    constructor
    · rintro ((h | ⟨j', h1, h2, h3⟩) | ⟨i', j', h1, h2, h3, h4, h5⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, j', le_rfl, by omega, by omega, by omega, h3⟩
      · exact Or.inr ⟨i', j', by omega, by omega, h3, h4, h5⟩
    · rintro (h | ⟨i', j', h1, h2, h3, h4, h5⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; exact Or.inl (Or.inr ⟨j', by omega, by omega, h5⟩)
        · exact Or.inr ⟨i', j', by omega, by omega, h3, h4, h5⟩

lemma ddJ_nodup (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ∀ (kk j : ℕ) (l : List (EuclideanSpace ℝ (Fin d))), l.Nodup → (ddJ x i j kk l).Nodup := by
  intro kk
  induction kk with
  | zero => intro j l h; exact h
  | succ kk ih => intro j l h; exact ih _ _ (ddStep_nodup h _)

lemma ddI_nodup (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ (kk i : ℕ) (l : List (EuclideanSpace ℝ (Fin d))), l.Nodup → (ddI x n i kk l).Nodup := by
  intro kk
  induction kk with
  | zero => intro i l h; exact h
  | succ kk ih => intro i l h; exact ih _ _ (ddJ_nodup x i _ _ _ h)

lemma ddJ_length (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ∀ (kk j : ℕ) (l : List (EuclideanSpace ℝ (Fin d))),
      l.length ≤ (ddJ x i j kk l).length ∧ (ddJ x i j kk l).length ≤ l.length + kk := by
  intro kk
  induction kk with
  | zero => intro j l; simp [ddJ]
  | succ kk ih =>
    intro j l
    have h1 := ddStep_length_le l (x i - x j)
    have h2 := ih (j + 1) (ddStep l (x i - x j))
    simp only [ddJ]; omega

lemma ddI_length (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ (kk i : ℕ) (l : List (EuclideanSpace ℝ (Fin d))),
      l.length ≤ (ddI x n i kk l).length ∧ (ddI x n i kk l).length ≤ l.length + kk * n := by
  intro kk
  induction kk with
  | zero => intro i l; simp [ddI]
  | succ kk ih =>
    intro i l
    have h1 := ddJ_length x i (n - (i + 1)) (i + 1) l
    have h2 := ih (i + 1) (ddJ x i (i + 1) (n - (i + 1)) l)
    simp only [ddI]
    have : n - (i + 1) ≤ n := Nat.sub_le _ _
    constructor
    · omega
    · have e : (kk + 1) * n = kk * n + n := by ring
      omega

lemma ddList_nodup (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : (ddList x n).Nodup :=
  ddI_nodup x n n 0 [] List.nodup_nil

lemma ddList_mem (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ ddList x n ↔ ∃ i j, i < j ∧ j < n ∧ w = x i - x j := by
  unfold ddList
  rw [ddI_mem]
  constructor
  · rintro (h | ⟨i, j, _, _, h3, h4, h5⟩)
    · simp at h
    · exact ⟨i, j, h3, h4, h5⟩
  · rintro ⟨i, j, h3, h4, h5⟩; exact Or.inr ⟨i, j, by omega, by omega, h3, h4, h5⟩

lemma ddList_length (x : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : (ddList x n).length ≤ n * n := by
  have := (ddI_length x n n 0 []).2; simpa [ddList] using this

end DetANN.Supplement.Thm32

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

lemma inp_mem0 : (inputState Y δ).core.mem 0 = δ := by
  simp [inputState, PNormReg.initState]

lemma inp_pts (g : Fin N) (j : Fin m) :
    (inputState Y δ).core.mem (1 + (g : ℤ) * m + j) = Y g j := by
  have hz : (1 + (g : ℤ) * m + j) = ((g * m + j + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [inputState, PNormReg.initState]
  rw [if_pos (by positivity), hz, Int.toNat_natCast, List.getD_cons_succ]
  exact flat_getD' m N (fun i j => Y i j) g g.isLt j j.isLt

lemma inp_pc : (inputState Y δ).core.pc = 0 := rfl

lemma inp_halted : (inputState Y δ).halted = false := rfl

lemma inp_ptrs : (inputState Y δ).core.ptrs = fun _ => 0 := rfl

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

lemma preT_le (n k N m p₀ Z : ℕ) (hZ : 1 ≤ Z) (hn : n ≤ Z) (hd : 2 ^ k ≤ Z) (hk : k ≤ Z)
    (hN : N ≤ Z ^ 2) (hp : p₀ ≤ 6 * Z) (hL : 2 ^ m ≤ Z ^ 3) (hm : m ≤ Z ^ 3) :
    preT n k N m p₀ ≤ 35123696 * Z ^ 13 := by
  have hZ0 : 0 < Z := hZ
  have z2 : Z ≤ Z ^ 2 := by nlinarith
  have p12 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ0
  have z23 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ0 (by norm_num)
  have z34 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ0 (by norm_num)
  have z45 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ0 (by norm_num)
  have z59 : Z ^ 5 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ0 (by norm_num)
  have z913 : Z ^ 9 ≤ Z ^ 13 := Nat.pow_le_pow_right hZ0 (by norm_num)
  -- EVAL
  have hE : evalB N (2 ^ k) (2 ^ m) p₀ ≤ 17561600 * Z ^ 9 := by
    unfold evalB
    have e1 : N + 1 ≤ 2 * Z ^ 2 := by omega
    have e2 : 2 ^ k + 1 ≤ 2 * Z := by omega
    have e3 : 2 ^ m + 1 ≤ 2 * Z ^ 3 := by omega
    have e4 : 2 ^ k + 4 * p₀ + 3 ≤ 28 * Z := by omega
    calc 100 * (N + 1) * (2 ^ k + 1) * (2 ^ m + 1) * (2 ^ k + 4 * p₀ + 3) ^ 3
        ≤ 100 * (2 * Z ^ 2) * (2 * Z) * (2 * Z ^ 3) * (28 * Z) ^ 3 := by gcongr
      _ = 17561600 * Z ^ 9 := by ring
  have hG : 2 ^ m * 2 ^ k * (2 * evalB N (2 ^ k) (2 ^ m) p₀ + 14) + 3 ≤ 35123217 * Z ^ 13 := by
    have h1 : 2 * evalB N (2 ^ k) (2 ^ m) p₀ + 14 ≤ 35123214 * Z ^ 9 := by omega
    calc 2 ^ m * 2 ^ k * (2 * evalB N (2 ^ k) (2 ^ m) p₀ + 14) + 3
        ≤ Z ^ 3 * Z * (35123214 * Z ^ 9) + 3 := by gcongr
      _ = 35123214 * Z ^ 13 + 3 := by ring
      _ ≤ 35123217 * Z ^ 13 := by omega
  -- dedupe
  have hpB : pairB (2 ^ k) (n * n) ≤ 40 * Z ^ 3 := by
    unfold pairB
    calc 10 * 2 ^ k + 10 + n * n * (12 * 2 ^ k + 8) ≤ 10 * Z + 10 + Z * Z * (12 * Z + 8) := by gcongr
      _ = 10 * Z + 10 + 12 * Z ^ 3 + 8 * Z ^ 2 := by ring
      _ ≤ 40 * Z ^ 3 := by omega
  have hD : n * (n * pairB (2 ^ k) (n * n) + 8) + 7 ≤ 55 * Z ^ 5 := by
    calc n * (n * pairB (2 ^ k) (n * n) + 8) + 7 ≤ Z * (Z * (40 * Z ^ 3) + 8) + 7 := by gcongr
      _ = 40 * Z ^ 5 + 8 * Z + 7 := by ring
      _ ≤ 55 * Z ^ 5 := by omega
  -- setup
  have hS : 25 + 4 * n + 6 * k + 4 * 2 ^ k + 2 ^ k * (k * (10 * 2 ^ k + 8) + 5 * 2 ^ k + 14) ≤
      76 * Z ^ 3 := by
    calc 25 + 4 * n + 6 * k + 4 * 2 ^ k + 2 ^ k * (k * (10 * 2 ^ k + 8) + 5 * 2 ^ k + 14)
        ≤ 25 + 4 * Z + 6 * Z + 4 * Z + Z * (Z * (10 * Z + 8) + 5 * Z + 14) := by gcongr
      _ = 25 + 28 * Z + 13 * Z ^ 2 + 10 * Z ^ 3 := by ring
      _ ≤ 76 * Z ^ 3 := by omega
  -- parameters
  have hP : 48 + 4 * N + 40 * (N * 2 ^ k) + 6 * m + 40 * p₀ + 4 * 2 ^ m + 5 * (2 ^ m * 2 ^ k) ≤
      347 * Z ^ 4 := by
    calc 48 + 4 * N + 40 * (N * 2 ^ k) + 6 * m + 40 * p₀ + 4 * 2 ^ m + 5 * (2 ^ m * 2 ^ k)
        ≤ 48 + 4 * Z ^ 2 + 40 * (Z ^ 2 * Z) + 6 * Z ^ 3 + 40 * (6 * Z) + 4 * Z ^ 3 + 5 * (Z ^ 3 * Z) := by
          gcongr
      _ = 48 + 4 * Z ^ 2 + 50 * Z ^ 3 + 240 * Z + 5 * Z ^ 4 := by ring
      _ ≤ 347 * Z ^ 4 := by omega
  unfold preT
  omega

lemma p0_le_nat {N d n : ℕ} (hn : 1 ≤ n) (hN : N ≤ n * n) (hd : d ≤ n) : momentOrder N d ≤ 3 * n := by
  have h := p0_le hn hN hd
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
  have : (momentOrder N d : ℝ) ≤ 3 * n := by linarith
  exact_mod_cast this

lemma cube_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : a * b * (c * c) ≤ (a * b * c) ^ 3 := by
  have h1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ a * b * c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : a * b * (c * c) ≤ (a * b * c) * (a * b * c) := by
    have : a * b * (c * c) = (a * b * c) * c := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (le_trans (by nlinarith) (Nat.le_mul_of_pos_left c (by positivity)))
  calc a * b * (c * c) ≤ (a * b * c) * (a * b * c) := this
    _ ≤ (a * b * c) * (a * b * c) * (a * b * c) := Nat.le_mul_of_pos_right _ (by positivity)
    _ = (a * b * c) ^ 3 := by ring

lemma L_le_cube (Q n T m p₀ : ℕ) (τ : ℝ) (hτ : 0 < τ) (hn1 : 1 ≤ n) (hT1 : 1 ≤ T)
    (hTi : τ⁻¹ ≤ T) (hp3 : p₀ ≤ 3 * n)
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (τ * τ) < (Q : ℝ) * p₀) :
    2 ^ m ≤ ((1 + 6 * Q) * n * T) ^ 3 := by
  have hr := reps_spec.2.2 m ((Q : ℝ) * p₀) τ hτ hmin
  have hp3r : (p₀ : ℝ) ≤ 3 * n := by exact_mod_cast hp3
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  have hp0 : (0 : ℝ) ≤ p₀ := by positivity
  have hti : (0 : ℝ) ≤ τ⁻¹ := by positivity
  have hX : 2 * ((Q : ℝ) * p₀) / (τ * τ) ≤ 6 * Q * n * (T * T) := by
    have e : 2 * ((Q : ℝ) * p₀) / (τ * τ) = (2 * ((Q : ℝ) * p₀)) * (τ⁻¹ * τ⁻¹) := by field_simp
    rw [e]
    have h1 : 2 * ((Q : ℝ) * p₀) ≤ 6 * Q * n := by nlinarith
    have h2 : τ⁻¹ * τ⁻¹ ≤ (T : ℝ) * T := mul_le_mul hTi hTi hti (by positivity)
    calc (2 * ((Q : ℝ) * p₀)) * (τ⁻¹ * τ⁻¹) ≤ (6 * Q * n) * (T * T) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 6 * Q * n * (T * T) := by ring
  have hnT : (1 : ℝ) ≤ n * (T * T) := by
    have a : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have b : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have : (1 : ℝ) ≤ T * T := by nlinarith
    nlinarith
  have hr2 : (2 : ℝ) ^ m ≤ (((1 + 6 * Q) * n * (T * T) : ℕ) : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ m ≤ max 1 (2 * ((Q : ℝ) * p₀) / (τ * τ)) := hr
      _ ≤ 1 + 6 * Q * n * (T * T) := max_le (by nlinarith) (by linarith)
      _ = 1 + 6 * (Q : ℝ) * (n * (T * T)) := by ring
      _ ≤ n * (T * T) + 6 * (Q : ℝ) * (n * (T * T)) := by linarith
      _ = (1 + 6 * Q) * n * (T * T) := by ring
  have : 2 ^ m ≤ (1 + 6 * Q) * n * (T * T) := by exact_mod_cast hr2
  exact le_trans this (cube_le (by omega) hn1 hT1)

lemma Z_le (Q n T k : ℕ) (τ : ℝ) (hτ : 0 < τ) (hTr : (T : ℝ) ≤ 2 * τ⁻¹) :
    (((1 + 6 * Q) * n * T : ℕ) : ℝ) ≤ 2 * (1 + 6 * Q) * ((n : ℝ) * (2 ^ k : ℕ) / τ) := by
  push_cast
  have hd1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hti : (0 : ℝ) ≤ 2 * τ⁻¹ := by positivity
  have h1 : (n : ℝ) * T ≤ n * (2 * τ⁻¹) := mul_le_mul_of_nonneg_left hTr hn0
  have h2 : (n : ℝ) * (2 * τ⁻¹) ≤ n * 2 ^ k * (2 * τ⁻¹) := by
    have : (n : ℝ) ≤ n * 2 ^ k := le_mul_of_one_le_right hn0 hd1
    exact mul_le_mul_of_nonneg_right this hti
  have hQ : (0 : ℝ) ≤ 1 + 6 * Q := by positivity
  calc (1 + 6 * (Q : ℝ)) * n * T = (1 + 6 * Q) * (n * T) := by ring
    _ ≤ (1 + 6 * Q) * (n * 2 ^ k * (2 * τ⁻¹)) := mul_le_mul_of_nonneg_left (h1.trans h2) hQ
    _ = 2 * (1 + 6 * Q) * (n * 2 ^ k / τ) := by rw [div_eq_mul_inv]; ring

lemma time_le (Q n k m N p₀ t : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) (hn1 : 1 ≤ n)
    (hdn : 2 ^ k ≤ n) (hNn : N ≤ n * n) (hp3 : p₀ ≤ 3 * n)
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (τ * τ) < (Q : ℝ) * p₀) (ht : t ≤ preT n k N m p₀) :
    (t : ℝ) ≤ (35123696 * (2 * (1 + 6 * Q)) ^ 13 : ℕ) * ((n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13 := by
  set T : ℕ := ⌈τ⁻¹⌉₊ with hT
  have hτi : 1 < τ⁻¹ := (one_lt_inv₀ hτ).2 hτ1
  have hTi : τ⁻¹ ≤ T := Nat.le_ceil _
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) < T := lt_of_lt_of_le hτi hTi
    exact_mod_cast this.le
  have hTr : (T : ℝ) ≤ 2 * τ⁻¹ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ τ⁻¹ by positivity); rw [← hT] at this; linarith
  set Z : ℕ := (1 + 6 * Q) * n * T with hZ
  have hnZ : n ≤ Z := by
    simp only [hZ]
    calc n = 1 * n * 1 := by ring
      _ ≤ (1 + 6 * Q) * n * T := by gcongr <;> omega
  have hZ1 : 1 ≤ Z := le_trans hn1 hnZ
  have hLZ := L_le_cube Q n T m p₀ τ hτ hn1 hT1 hTi hp3 hmin
  have hNZ : N ≤ Z ^ 2 := by
    have : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnZ hnZ
    omega
  have hB := preT_le n k N m p₀ Z hZ1 hnZ (le_trans hdn hnZ)
    (le_trans (Nat.lt_two_pow_self).le (le_trans hdn hnZ)) hNZ (by omega) hLZ
    (le_trans (Nat.lt_two_pow_self).le hLZ)
  have hZr := Z_le Q n T k τ hτ hTr
  rw [← hZ] at hZr
  have ht' : (t : ℝ) ≤ 35123696 * (Z : ℝ) ^ 13 := by exact_mod_cast le_trans ht hB
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  have hpow : (Z : ℝ) ^ 13 ≤ (2 * (1 + 6 * Q)) ^ 13 * ((n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hZ0 (by linarith) 13
  calc (t : ℝ) ≤ 35123696 * (Z : ℝ) ^ 13 := ht'
    _ ≤ 35123696 * ((2 * (1 + 6 * Q)) ^ 13 * ((n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13) := by gcongr
    _ = (35123696 * (2 * (1 + 6 * Q)) ^ 13 : ℕ) * ((n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13 := by
      push_cast; ring

end DetANN.Supplement.Thm32

-- ===== T11_PreTime =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN

lemma preT_mono_n {n n' : ℕ} (h : n ≤ n') (k N m p₀ : ℕ) : preT n k N m p₀ ≤ preT n' k N m p₀ := by
  unfold preT pairB
  have h1 : n * n ≤ n' * n' := Nat.mul_le_mul h h
  have h2 : n * n * (12 * 2 ^ k + 8) ≤ n' * n' * (12 * 2 ^ k + 8) := Nat.mul_le_mul_right _ h1
  have h3 : n * (n * (10 * 2 ^ k + 10 + n * n * (12 * 2 ^ k + 8)) + 8) ≤
      n' * (n' * (10 * 2 ^ k + 10 + n' * n' * (12 * 2 ^ k + 8)) + 8) :=
    Nat.mul_le_mul h (by gcongr)
  omega

/-- The time of `pre` on `n` points of dimension `2^k ≤ 2n`. -/
lemma pre_time2 (Q n k m N p₀ t : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) (hn1 : 1 ≤ n)
    (hdn : 2 ^ k ≤ 2 * n) (hNn : N ≤ n * n) (hp : p₀ = momentOrder N (2 ^ k))
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (τ * τ) < (Q : ℝ) * p₀) (ht : t ≤ preT n k N m p₀) :
    (t : ℝ) ≤ ((35123696 * (2 * (1 + 6 * Q)) ^ 13 : ℕ) : ℝ) * (2 * (n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13 := by
  have hN2 : N ≤ (2 * n) * (2 * n) := le_trans hNn (Nat.mul_le_mul (by omega) (by omega))
  have hp3 : p₀ ≤ 3 * (2 * n) := hp ▸ p0_le_nat (by omega) hN2 hdn
  have := time_le Q (2 * n) k m N p₀ t τ hτ hτ1 (by omega) hdn hN2 hp3 hmin
    (le_trans ht (preT_mono_n (by omega) _ _ _ _))
  simpa using this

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

lemma inp_len : (List.ofFn fun i : Fin N => List.ofFn fun j : Fin m => Y i j).flatten.length = N * m := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

lemma inp_mem_neg (z : ℤ) (hz : z < 0) : (inputState Y δ).core.mem z = 0 := by
  simp [inputState, PNormReg.initState, not_le.2 hz]

lemma inp_mem_big (z : ℤ) (hz : ((N * m : ℕ) : ℤ) < z) : (inputState Y δ).core.mem z = 0 := by
  simp only [inputState, PNormReg.initState]
  rw [if_pos (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((N * m + 1 + j : ℕ) : ℤ) := ⟨(z - (N * m : ℕ) - 1).toNat, by omega⟩
  rw [Int.toNat_natCast, show N * m + 1 + j = (N * m + j) + 1 by ring, List.getD_cons_succ]
  exact List.getD_eq_default _ _ (by rw [inp_len]; omega)

lemma inp_im_out (z : ℤ) (h0 : z ≠ 0) (h1 : z ≠ 1) : (inputState Y δ).integerMemory z = 0 := by
  simp only [inputState, PNormReg.initState]
  split_ifs with hz
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 2 : ℕ) : ℤ) := ⟨(z - 2).toNat, by omega⟩
    rw [Int.toNat_natCast]; simp
  · rfl

lemma inp_cursor : (inputState Y δ).cursor = 0 := rfl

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

/-- The frame of the relocated `pre` run started from the real state `r`. -/
def preFrame (nR nQ : ℕ) (bT RT : ℤ) (r : State) : Frame :=
  ⟨nR, nQ, bT, RT, r.cursor, r.work, r.core.mem, r.integerMemory⟩

/-- **The relocated `pre` run.** -/
lemma pre_reloc (k n : ℕ) (P' : Fin n → EuclideanSpace ℝ (Fin (2 ^ k))) (τ : ℝ) (nR nQ : ℕ)
    (hU : UsesBelow (pre (c0 : ℚ) 0) nR nQ) (Xl : ℤ) (hlit : LitBound (pre (c0 : ℚ) 0) Xl) (hXl : 1 ≤ Xl)
    (t : ℕ) (bT RT Y : ℤ) (r : State) (hpc : r.core.pc = 485) (hh : r.halted = false)
    (h46 : r.core.ptrs 46 = bT) (hreg : ∀ i < nR, r.core.regs (100 + i) = 0)
    (hptr : ∀ q < nQ, r.core.ptrs (100 + q) = 0)
    (hmem : ∀ z, |z| ≤ RT → r.core.mem (bT + z) = (inputState P' τ).core.mem z)
    (him : ∀ z, |z| ≤ RT → r.integerMemory (bT + z) = (inputState P' τ).integerMemory z)
    (hYn : (n : ℤ) ≤ Y) (hYd : ((2 ^ k : ℕ) : ℤ) ≤ Y) (hXY : Xl ≤ Y) (hR : Y * 2 ^ t ≤ RT)
    (hht : (run (pre (c0 : ℚ) 0) (inputState P' τ) detTape t).halted = true) :
    ∃ t', Agree ⟨485, 100, 100, 46, 50, 1299⟩ (preFrame nR nQ bT RT r) (run Q r detTape t')
        (run (pre (c0 : ℚ) 0) (inputState P' τ) detTape t) ∧
      (run Q r detTape t').core.pc = 1299 ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten (pre (c0 : ℚ) 0) (inputState P' τ) t).image
        (fun c => (c.1, bT + c.2)) ∧
      (∀ x, (∀ q < nQ, x ≠ 100 + q) → x ≠ 50 → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < nR, x ≠ 100 + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hEm := emb_trans hE (emb_pre c0 Cb K Cp X3)
  have hV : Valid ⟨485, 100, 100, 46, 50, 1299⟩ (preFrame nR nQ bT RT r) :=
    ⟨by decide, fun q _ => ⟨by simp; omega, by simp; omega⟩⟩
  have hS : Sim ⟨485, 100, 100, 46, 50, 1299⟩ (preFrame nR nQ bT RT r) r (inputState P' τ) := by
    refine ⟨⟨fun i hi => by rw [hreg i hi]; rfl, fun q hq => by rw [hptr q hq]; rfl, h46, hmem, him,
      fun y _ => rfl, fun y _ => rfl, by simp [preFrame, inp_cursor], by simp [preFrame, inp_work]⟩, hh,
      inp_halted _ _, by rw [hpc, inp_pc]⟩
  exact reloc_sim_cellsF _ _ _ _ Xl hEm hV hU hlit hXl t Y r _ hS
    (inp_bounded P' τ Y hYn (by exact_mod_cast hYd)) hXY hR hht

end DetANN.Thm11

-- ===== T11_Lit =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma litBound_app {A B : Program} {X : ℤ} (hA : LitBound A X) (hB : LitBound B X) : LitBound (A ++ B) X :=
  fun q c h => (List.mem_append.1 h).elim (hA q c) (hB q c)

lemma lit_preA (q : ℚ) (off : ℕ) : LitBound (preA q off) 2 := by
  intro a c hop; unfold preA at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB0 (q : ℚ) (off : ℕ) : LitBound (preB0 q off) 2 := by
  intro a c hop; unfold preB0 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB1 (q : ℚ) (off : ℕ) : LitBound (preB1 q off) 2 := by
  intro a c hop; unfold preB1 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB2 (q : ℚ) (off : ℕ) : LitBound (preB2 q off) 2 := by
  intro a c hop; unfold preB2 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB3 (q : ℚ) (off : ℕ) : LitBound (preB3 q off) 2 := by
  intro a c hop; unfold preB3 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB4 (q : ℚ) (off : ℕ) : LitBound (preB4 q off) 2 := by
  intro a c hop; unfold preB4 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB5 (q : ℚ) (off : ℕ) : LitBound (preB5 q off) 2 := by
  intro a c hop; unfold preB5 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_preB6 (q : ℚ) (off : ℕ) : LitBound (preB6 q off) 2 := by
  intro a c hop; unfold preB6 at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_fw (off : ℕ) : LitBound (fw off) 2 := by
  intro a c hop; unfold fw at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_pre (q : ℚ) (off : ℕ) : LitBound (pre q off) 2 := by
  unfold pre
  exact litBound_app (litBound_app (lit_preA q off) (lit_fw _))
    (litBound_app (litBound_app (litBound_app (litBound_app (litBound_app (litBound_app (lit_preB0 q off)
      (lit_preB1 q off)) (lit_preB2 q off)) (lit_preB3 q off)) (lit_preB4 q off)) (lit_preB5 q off))
      (lit_preB6 q off))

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

-- ===== T11_PreA5 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma BT_le (c0 n dp kk : ℕ) (τ : ℝ) : BT c0 n dp kk τ ≤ (2 ^ JT c0 n dp kk τ : ℕ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈BT c0 n dp kk τ⌉₊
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

/-- **`L τ² ≤ (1 + 6c₀) n`.** -/
lemma reps_bound (c0 n m p0 : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) (hn : 1 ≤ n) (hp : p0 ≤ 3 * n)
    (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (τ * τ) < (c0 : ℝ) * p0) :
    (2 : ℝ) ^ m * (τ * τ) ≤ (1 + 6 * c0) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) ≤ c0 := by positivity
  have hττ : τ * τ ≤ 1 := by nlinarith
  rcases m with _ | m'
  · simp; nlinarith
  · have h := hmin m' (by omega)
    have hp' : (c0 : ℝ) * p0 ≤ c0 * (3 * n) := mul_le_mul_of_nonneg_left (by exact_mod_cast hp) hc
    rw [pow_succ]; nlinarith

/-- **The radius obligation.** -/
lemma radius_ok (c0 n k m N t : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) (hn : 1 ≤ n) (hdn : 2 ^ k ≤ 2 * n)
    (hNn : N ≤ n * n) (hmin : ∀ m' : ℕ, m' < m → 2 ^ m' * (τ * τ) < (c0 : ℝ) * (momentOrder N (2 ^ k) : ℕ))
    (ht : (t : ℝ) ≤ ((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * (2 * (n : ℝ) * (2 ^ k : ℕ) / τ) ^ 13) :
    t + (n + 1) * TE (2 ^ m) k ≤ 2 ^ JT c0 n (2 ^ k) k τ := by
  have hL := reps_bound c0 n m _ τ hτ hτ1 hn (p0_le_3n N (2 ^ k) n hn hNn hdn) hmin
  have hττ : 0 < τ * τ := by positivity
  have hTE : (((n + 1) * TE (2 ^ m) k : ℕ) : ℝ) ≤
      ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * n * (2 ^ k : ℕ) * (k + 1) / (τ * τ) := by
    rw [le_div_iff₀ hττ]
    unfold TE; push_cast
    have A : (0 : ℝ) ≤ 82 * ((n : ℝ) + 1) * 2 ^ k * (1 + k) := by positivity
    calc ((n : ℝ) + 1) * (82 * (2 ^ m * 2 ^ k * (1 + k))) * (τ * τ) =
          (82 * ((n : ℝ) + 1) * 2 ^ k * (1 + k)) * (2 ^ m * (τ * τ)) := by ring
      _ ≤ (82 * ((n : ℝ) + 1) * 2 ^ k * (1 + k)) * ((1 + 6 * c0) * n) := mul_le_mul_of_nonneg_left hL A
      _ = (82 * (1 + 6 * c0) * n * 2 ^ k * (1 + k)) * ((n : ℝ) + 1) := by ring
      _ ≤ (82 * (1 + 6 * c0) * n * 2 ^ k * (1 + k)) * (n + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hB := BT_le c0 n (2 ^ k) k τ
  unfold BT at hB
  have : ((t + (n + 1) * TE (2 ^ m) k : ℕ) : ℝ) ≤ ((2 ^ JT c0 n (2 ^ k) k τ : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith
  exact_mod_cast this

end DetANN.Thm11

-- ===== T11_Links =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

variable {d n : ℕ}

/-- The padded points. -/
noncomputable def padPts (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin (2 ^ k)) :=
  fun i => padVec (2 ^ k) (P i)

lemma ddList_toFinset (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) :
    (ddList (ptSeq (padPts k P)) n).toFinset = diffSet k P := by
  ext w
  rw [List.mem_toFinset, ddList_mem]
  simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hj, rfl⟩
    refine ⟨⟨i, by omega⟩, ⟨j, hj⟩, by simpa using hij, ?_⟩
    simp [ptSeq, padPts, show i < n by omega, hj]
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨i, j, hij, j.isLt, ?_⟩
    simp [ptSeq, padPts, i.isLt, j.isLt]

lemma ddList_length_eq (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) :
    (ddList (ptSeq (padPts k P)) n).length = (diffSet k P).card := by
  rw [← ddList_toFinset, List.toFinset_card_of_nodup (ddList_nodup _ _)]

end DetANN.Thm11

-- ===== T11_Math =====
namespace DetANN.Thm11

open Finset

lemma padVec_injective {d : ℕ} (m : ℕ) (hd : d ≤ m) :
    Function.Injective (padVec (d := d) m) := by
  intro x y h
  ext r
  have := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨r, by omega⟩) h
  simpa [padVec, r.isLt] using this

end DetANN.Thm11

-- ===== T11_Window =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

variable {d n : ℕ}

lemma padPts_apply (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (c : Fin (2 ^ k)) :
    padPts k P i c = if h : (c : ℕ) < d then P i ⟨c, h⟩ else 0 := rfl

/-- **The real memory of the window.** -/
lemma window_mem (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hd : d ≤ 2 ^ k) (τ : ℝ) (bT RT : ℤ) (mem : ℤ → ℝ)
    (h0 : mem bT = τ)
    (hrow : ∀ i c : ℕ, (hi : i < n) → (hc : c < d) →
      mem (bT + 1 + ((i * 2 ^ k + c : ℕ) : ℤ)) = P ⟨i, hi⟩ ⟨c, hc⟩)
    (hzero : ∀ z, bT - RT ≤ z → z ≠ bT →
      ¬ (∃ i : ℕ, i < n ∧ bT + 1 + (i : ℤ) * ((2 ^ k : ℕ) : ℤ) ≤ z ∧ z < bT + 1 + (i : ℤ) * ((2 ^ k : ℕ) : ℤ) + d) →
      mem z = 0) :
    ∀ z, |z| ≤ RT → mem (bT + z) = (inputState (padPts k P) τ).core.mem z := by
  intro z hz
  have hz1 := (abs_le.1 hz).1
  have hk0 : 0 < 2 ^ k := by positivity
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [inp_mem_neg _ _ z hneg]
    exact hzero _ (by linarith) (by intro h; linarith) (by
      rintro ⟨i, -, h1, -⟩; have : (0 : ℤ) ≤ (i : ℤ) * ((2 ^ k : ℕ) : ℤ) := by positivity
      linarith)
  · rw [add_zero, h0, inp_mem0]
  · obtain ⟨w, rfl⟩ : ∃ w : ℕ, z = 1 + w := ⟨(z - 1).toNat, by omega⟩
    have hw := Nat.div_add_mod w (2 ^ k)
    set i := w / 2 ^ k with hi
    set c := w % 2 ^ k with hc
    have hc' : c < 2 ^ k := Nat.mod_lt _ hk0
    by_cases hin : i < n
    · have hz' : (1 + (w : ℤ)) = 1 + ((⟨i, hin⟩ : Fin n) : ℕ) * ((2 ^ k : ℕ) : ℤ) + ((⟨c, hc'⟩ : Fin (2 ^ k)) : ℕ) := by
        simp only; rw [← hw]; push_cast; ring
      rw [hz', inp_pts, padPts_apply]
      by_cases hcd : c < d
      · rw [dif_pos hcd, ← hrow i c hin hcd]; congr 1; push_cast; ring
      · rw [dif_neg hcd]
        apply hzero _ (by linarith) (by intro h; linarith)
        rintro ⟨i', hi', h1, h2⟩
        -- the cell is in row `i` at column `c ≥ d`; row `i'` columns `< d`
        simp only at h1 h2
        have hcz : (d : ℤ) ≤ c := by exact_mod_cast (not_lt.1 hcd)
        have hcz' : (c : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hc'
        have hdz : (d : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hd
        rcases lt_trichotomy i' i with h | rfl | h
        · have := mul_le_mul_of_nonneg_right (show (i' : ℤ) + 1 ≤ i by exact_mod_cast h)
            (by positivity : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ))
          linarith
        · push_cast at h2 hcz hcz' hdz ⊢; linarith
        · have := mul_le_mul_of_nonneg_right (show (i : ℤ) + 1 ≤ i' by exact_mod_cast h)
            (by positivity : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ))
          have : (0 : ℤ) ≤ c := by positivity
          linarith
    · rw [inp_mem_big _ _ _ (by
        have : n * 2 ^ k ≤ w := by
          have := Nat.mul_le_mul_right (2 ^ k) (not_lt.1 hin); rw [← hw]; nlinarith
        push_cast; have : ((n * 2 ^ k : ℕ) : ℤ) ≤ w := by exact_mod_cast this
        push_cast at this; linarith)]
      apply hzero _ (by linarith) (by intro h; linarith)
      rintro ⟨i', hi', h1, h2⟩
      have : n * 2 ^ k ≤ w := by
        have := Nat.mul_le_mul_right (2 ^ k) (not_lt.1 hin); rw [← hw]; nlinarith
      have hwz : ((n * 2 ^ k : ℕ) : ℤ) ≤ w := by exact_mod_cast this
      have := mul_le_mul_of_nonneg_right (show (i' : ℤ) + 1 ≤ n by exact_mod_cast hi')
        (by positivity : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ))
      have hdz : (d : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hd
      push_cast at hwz this hdz h2 ⊢; linarith

/-- **The integer memory of the window.** -/
lemma window_im (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (bT RT : ℤ) (im : ℤ → ℤ)
    (h0 : im bT = n) (h1 : im (bT + 1) = ((2 ^ k : ℕ) : ℤ))
    (hzero : ∀ z, bT - RT ≤ z → z ≠ bT → z ≠ bT + 1 → im z = 0) :
    ∀ z, |z| ≤ RT → im (bT + z) = (inputState (padPts k P) τ).integerMemory z := by
  intro z hz
  have hz1 := (abs_le.1 hz).1
  by_cases e0 : z = 0
  · subst e0; rw [add_zero, h0, inp_im0]
  by_cases e1 : z = 1
  · subst e1; rw [h1, inp_im1]
  rw [inp_im_out _ _ z e0 e1]
  exact hzero _ (by linarith) (by intro h; exact e0 (by linarith)) (by intro h; exact e1 (by linarith))

end DetANN.Thm11

-- ===== T11_Uses =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma usesBelow_app {A B : Program} {nR nQ : ℕ} (hA : UsesBelow A nR nQ) (hB : UsesBelow B nR nQ) :
    UsesBelow (A ++ B) nR nQ :=
  fun ins h => (List.mem_append.1 h).elim (hA ins) (hB ins)

lemma usesBelow_mono' {A : Program} {nR nQ nR' nQ' : ℕ} (h : UsesBelow A nR nQ) (hR : nR ≤ nR')
    (hQ : nQ ≤ nQ') : UsesBelow A nR' nQ' := by
  intro ins hins
  have := h ins hins
  cases ins with
  | core i => cases i <;> simp only [InstrOK] at this ⊢ <;> omega
  | _ => simp only [InstrOK] at this ⊢ <;> omega

lemma ub_preA (q : ℚ) (off : ℕ) : UsesBelow (preA q off) 25 59 := by
  intro ins hins; unfold preA at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB0 (q : ℚ) (off : ℕ) : UsesBelow (preB0 q off) 25 59 := by
  intro ins hins; unfold preB0 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB1 (q : ℚ) (off : ℕ) : UsesBelow (preB1 q off) 25 59 := by
  intro ins hins; unfold preB1 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB2 (q : ℚ) (off : ℕ) : UsesBelow (preB2 q off) 25 59 := by
  intro ins hins; unfold preB2 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB3 (q : ℚ) (off : ℕ) : UsesBelow (preB3 q off) 25 59 := by
  intro ins hins; unfold preB3 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB4 (q : ℚ) (off : ℕ) : UsesBelow (preB4 q off) 25 59 := by
  intro ins hins; unfold preB4 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB5 (q : ℚ) (off : ℕ) : UsesBelow (preB5 q off) 25 59 := by
  intro ins hins; unfold preB5 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_preB6 (q : ℚ) (off : ℕ) : UsesBelow (preB6 q off) 25 59 := by
  intro ins hins; unfold preB6 at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_fw (off : ℕ) : UsesBelow (fw off) 5 22 := by
  intro ins hins; unfold fw at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_pre (q : ℚ) (off : ℕ) : UsesBelow (pre q off) 25 59 := by
  unfold pre
  exact usesBelow_app (usesBelow_app (ub_preA q off) (usesBelow_mono' (ub_fw _) (by norm_num) (by norm_num)))
    (usesBelow_app (usesBelow_app (usesBelow_app (usesBelow_app (usesBelow_app (usesBelow_app (ub_preB0 q off)
      (ub_preB1 q off)) (ub_preB2 q off)) (ub_preB3 q off)) (ub_preB4 q off)) (ub_preB5 q off))
      (ub_preB6 q off))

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

lemma ndp_le_BT (c0 n dp kk : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) : ((n * dp : ℕ) : ℝ) ≤ BT c0 n dp kk τ := by
  unfold BT
  have h1 : (0 : ℝ) ≤ ((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * ((2 : ℝ) * n * dp / τ) ^ 13 := by positivity
  have hττ : 0 < τ * τ := by positivity
  have hττ1 : τ * τ ≤ 1 := by nlinarith
  set A : ℝ := ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * ((kk : ℝ) + 1) with hA
  have hA1 : 1 ≤ A := by
    have a1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have a2 : (1 : ℝ) ≤ ((82 * (1 + 6 * c0) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 82 * (1 + 6 * c0))
    have a3 : (1 : ℝ) ≤ (kk : ℝ) + 1 := by have := (Nat.cast_nonneg kk : (0 : ℝ) ≤ kk); (first | omega | linarith)
    have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) := by nlinarith
    rw [hA]; nlinarith
  have hnd : (0 : ℝ) ≤ (n : ℝ) * dp := by positivity
  have h2 : (n : ℝ) * dp ≤ ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * n * dp * (kk + 1) / (τ * τ) := by
    rw [le_div_iff₀ hττ]
    have e : ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * n * dp * (kk + 1) = A * ((n : ℝ) * dp) := by
      rw [hA]; ring
    rw [e]; nlinarith
  push_cast at h1 h2 ⊢; (first | omega | linarith)

lemma signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by cases b <;> simp [signOf]

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 4000000 in
/-- **Phase A and the relocated `pre`.** -/
lemma outer_pre_stage_ar (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (hP : Function.Injective P) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (u t m : ℕ) (wB : ℤ), u ≤ TA c0 n d ε + 2 * t ∧ t + (n + 1) * TE (2 ^ m) (Nat.clog 2 d) ≤ 2 ^ JA c0 n d ε ∧
      (run Q (inputState P ε) detTape u).core.pc = 1299 ∧ (run Q (inputState P ε) detTape u).halted = false ∧
      (run Q (inputState P ε) detTape u).work = u ∧
      (run Q (inputState P ε) detTape u).core.ptrs 0 = 0 ∧ (run Q (inputState P ε) detTape u).core.ptrs 1 = 1 ∧
      (run Q (inputState P ε) detTape u).core.ptrs 2 = 2 ∧ (run Q (inputState P ε) detTape u).core.ptrs 3 = n ∧
      (run Q (inputState P ε) detTape u).core.ptrs 4 = d ∧
      (run Q (inputState P ε) detTape u).core.ptrs 5 = ((dpOf d : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 6 = Nat.clog 2 d ∧
      (run Q (inputState P ε) detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q (inputState P ε) detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 15 = 64 ∧ (run Q (inputState P ε) detTape u).core.ptrs 36 = wB ∧
      (run Q (inputState P ε) detTape u).core.ptrs 40 = wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 45 = RTA c0 n d ε ∧
      (run Q (inputState P ε) detTape u).core.ptrs 46 =
        max (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ)) (1 + n * d) + 1 + RTA c0 n d ε ∧
      (run Q (inputState P ε) detTape u).core.regs 0 = ε ∧
      (run Q (inputState P ε) detTape u).core.regs 2 = tauOf ε ∧
      (run Q (inputState P ε) detTape u).core.regs 4 = ε * (1 / 100) ∧
      (∀ q, (run Q (inputState P ε) detTape u).core.ptrs (200 + q) = 0) ∧
      (∀ i, (run Q (inputState P ε) detTape u).core.regs (200 + i) = 0) ∧
      -- the pre run
      ((c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ) ≤ 2 ^ m * (tauOf ε * tauOf ε)) ∧
      (∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) <
        (c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ)) ∧
      -- the window `W_T`
      (∀ bT, (run Q (inputState P ε) detTape u).core.ptrs 46 = bT →
        (run Q (inputState P ε) detTape u).integerMemory bT = ((2 ^ m : ℕ) : ℤ) ∧
        (run Q (inputState P ε) detTape u).integerMemory (bT + 1) = ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
        (∀ (ℓ : Fin (2 ^ m)) (r : Fin (2 ^ Nat.clog 2 d)),
          (run Q (inputState P ε) detTape u).core.mem
              (bT + (-(2 ^ Nat.clog 2 d : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ Nat.clog 2 d + r))) =
            signOf (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
              (diffSet (Nat.clog 2 d) P) (2 ^ m) ℓ r)) ∧
        (∀ z, |z| ≤ RTA c0 n d ε → |(run Q (inputState P ε) detTape u).integerMemory (bT + z)| ≤
          ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ t) ∧
        (∀ z, ¬ (bT - RTA c0 n d ε ≤ z ∧ z ≤ bT + RTA c0 n d ε) →
          (run Q (inputState P ε) detTape u).core.mem z = (inputState P ε).core.mem z) ∧
        (∀ z, ¬ (bT - RTA c0 n d ε ≤ z ∧ z ≤ bT + RTA c0 n d ε) →
          ¬ (64 ≤ z ∧ z < wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ)) →
          (run Q (inputState P ε) detTape u).integerMemory z = (inputState P ε).integerMemory z)) ∧
      (∀ i : ℕ, i < n → (run Q (inputState P ε) detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      AllW (run Q (inputState P ε) detTape u) (Nat.clog 2 d) (walkLen ε) wB (dpOf d) ∧ 64 + (n : ℤ) ≤ wB := by
  set s0 := inputState P ε with hs0
  set k := Nat.clog 2 d with hk
  set τ := tauOf ε with hτdef
  have hτ : 0 < τ := by rw [hτdef]; unfold tauOf; positivity
  have hτ1 : τ < 1 := by
    rw [hτdef]; unfold tauOf
    have h2 : ε * ε < 1 := mul_lt_one_of_nonneg_of_lt_one_left hε.le hε1 hε1.le
    linarith only [h2]
  have hdd : d ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) d
  have hk2n : 2 ^ k ≤ 2 * n := two_pow_clog_le d n hd hdn
  -- phase A
  obtain ⟨u1, wB, hu1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a15, a36, a40, a45, a46, ar0, ar2, ar4,
    aRB, aW, hnb, aWin, aP, aR⟩ := outer_pre_phase_a Q c0 Cb K Cp X3 hE n d hn hd ε hε s0 (inp_pc _ _) (inp_halted _ _)
      (by rw [inp_ptrs]) (inp_im0 _ _) (inp_im1 _ _) (inp_mem0 _ _)
  set r := run Q s0 detTape u1 with hr
  set RT := RTA c0 n d ε with hRT
  set Y : ℤ := (n : ℤ) + (dpOf d : ℕ) + 3 with hY
  obtain ⟨bT, hbT⟩ : ∃ b, r.core.ptrs 46 = b := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := aWin bT hbT
  have hRT0 : 0 ≤ RT := by rw [hRT]; unfold RTA; positivity
  have hbRT : bT - RT = max (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ)) (1 + n * d) + 1 := by
    rw [← hbT, a46]; ring
  have hlow1 : (n : ℤ) * d + 1 < bT - RT := by
    rw [hbRT]; have := le_max_right (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ)) (1 + n * d)
    (first | omega | linarith)
  have hlow2 : wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ) < bT - RT := by
    rw [hbRT]; have := le_max_left (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ)) (1 + n * d)
    (first | omega | linarith)
  -- the padded points and the virtual run of `pre`
  set P' := padPts k P with hP'
  have hP'i : Function.Injective P' := fun i j h => hP (padVec_injective (2 ^ k) hdd h)
  obtain ⟨t, m, h1, h2, h3, hq, hmin, hI0, hI1, hSg⟩ := pre_run_padded (c0 : ℚ) k n P' hP'i τ hτ
  rw [ddList_length_eq] at h3 hq hmin hSg
  rw [ddList_toFinset] at hSg
  have hqr : (((c0 : ℚ) : ℝ)) = (c0 : ℝ) := by push_cast; rfl
  rw [hqr] at hq hmin
  -- the time of `pre`
  have htT : t + (n + 1) * TE (2 ^ m) k ≤ 2 ^ JA c0 n d ε := by
    have hNn : (diffSet k P).card ≤ n * n := by rw [← ddList_length_eq]; exact ddList_length _ n
    have h := pre_time2 c0 n k m (diffSet k P).card _ t τ hτ hτ1 (by omega) hk2n hNn rfl hmin h3
    exact radius_ok c0 n k m (diffSet k P).card t τ hτ hτ1 (by omega) hk2n hNn hmin h
  have ht : t ≤ 2 ^ JA c0 n d ε := le_trans (Nat.le_add_right _ _) htT
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hdp0 : (0 : ℤ) ≤ ((dpOf d : ℕ) : ℤ) := by positivity
  have hYpos : (1 : ℤ) ≤ Y := by rw [hY]; (first | omega | linarith)
  have hrowR : ((n * dpOf d : ℕ) : ℤ) + 1 ≤ RT := by
    have hb : ((n * dpOf d : ℕ) : ℝ) ≤ ((2 ^ JA c0 n d ε : ℕ) : ℝ) :=
      le_trans (ndp_le_BT c0 n (dpOf d) k τ hτ hτ1) (BT_le c0 n (dpOf d) k τ)
    have hb' : n * dpOf d < 2 ^ (2 ^ JA c0 n d ε) :=
      lt_of_le_of_lt (by exact_mod_cast hb) (Nat.lt_two_pow_self)
    have hz : ((n * dpOf d : ℕ) : ℤ) + 1 ≤ ((2 ^ (2 ^ JA c0 n d ε) : ℕ) : ℤ) := by exact_mod_cast hb'
    have hp : (0 : ℤ) ≤ (2 : ℤ) ^ (2 ^ JA c0 n d ε) := by positivity
    rw [hRT]; unfold RTA
    exact hz.trans (by have h' := hdp0; push_cast at h' ⊢; exact le_mul_of_one_le_left hp (by linarith only [hn0, h']))
  have hRt : Y * 2 ^ t ≤ RT := by
    rw [hRT]; unfold RTA
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) (by (first | omega | linarith))
  -- the relocated run
  have hzero_mem : ∀ z, bT - RT ≤ z → z ≠ bT →
      ¬ (∃ i : ℕ, i < n ∧ bT + 1 + (i : ℤ) * ((2 ^ k : ℕ) : ℤ) ≤ z ∧ z < bT + 1 + (i : ℤ) * ((2 ^ k : ℕ) : ℤ) + d) →
      r.core.mem z = 0 := fun z hz1 hz2 hz3 => by
    rw [w5 z hz2 hz3, hs0]
    exact inp_mem_big _ _ z (by push_cast; (first | omega | linarith))
  have hzero_im : ∀ z, bT - RT ≤ z → z ≠ bT → z ≠ bT + 1 → r.integerMemory z = 0 := fun z hz1 hz2 hz3 => by
    rw [w6 z (by rintro ⟨-, h⟩; (first | omega | linarith)) hz2 hz3, hs0]
    exact inp_im_out _ _ z (by intro h; (first | omega | linarith)) (by intro h; (first | omega | linarith))
  obtain ⟨t', hA, f1, f2, -, fP, fR⟩ := pre_reloc Q c0 Cb K Cp X3 hE k n P' τ 25 59 (ub_pre _ 0) 2 (lit_pre _ 0)
    (by norm_num) t bT RT Y r a1 a2 hbT
    (fun i _ => by rw [aR (100 + i) (by simp <;> omega)]; rfl) (fun q _ => by rw [aP (100 + q) (by simp <;> omega)]; rfl)
    (window_mem k P hdd τ bT RT r.core.mem w1 (fun i c hi hc => by
        rw [show bT + 1 + ((i * 2 ^ k + c : ℕ) : ℤ) = bT + 1 + ((i * dpOf d + c : ℕ) : ℤ) by rfl, w4 i c hi hc, hs0,
          show (1 : ℤ) + ((i * d + c : ℕ) : ℤ) = 1 + ((⟨i, hi⟩ : Fin n) : ℕ) * (d : ℤ) + ((⟨c, hc⟩ : Fin d) : ℕ) by
            push_cast; ring, inp_pts]) hzero_mem)
    (window_im k P τ bT RT r.integerMemory w2 w3 hzero_im)
    (by rw [hY]; (first | omega | linarith)) (by rw [hY]; simp only [dpOf] at hdp0 ⊢; (first | omega | linarith)) (by rw [hY]; (first | omega | linarith)) hRt h1
  set r2 := run Q r detTape t' with hr2
  obtain ⟨aRg, aQ, aB, aM, aI, aMo, aIo, aC, aWk⟩ := hA
  simp only [preFrame] at aM aI aMo aIo aWk
  have hw2 := run_work Q r detTape t' f2
  have hr0 : r.work = u1 := by rw [a3]; simp [hs0, inp_work]
  have Pp : ∀ x, x < 100 → x ≠ 50 → r2.core.ptrs x = r.core.ptrs x := fun x hx h50 =>
    fP x (fun q _ => by omega) h50
  have Rr : ∀ x, x < 100 → r2.core.regs x = r.core.regs x := fun x hx => fR x (fun i _ => by omega)
  -- the pre halted state is bounded
  have hBd := bounded_run (pre (c0 : ℚ) 0) detTape Y (inputState P' τ)
    (inp_bounded P' τ Y (by rw [hY]; (first | omega | linarith)) (by rw [hY]; simp only [dpOf] at hdp0 ⊢; (first | omega | linarith)))
    (fun q c h => le_trans (lit_pre _ 0 q c h) (by rw [hY]; (first | omega | linarith))) hYpos t
  refine ⟨u1 + t', t, m, wB, ?_, htT, ?_⟩
  · have : t' = 2 * t := by rw [hw2, h2] at aWk; omega
    omega
  rw [run_add, ← hr, ← hr2]
  refine ⟨f1, f2, by rw [hw2, hr0], by rw [Pp 0 (by norm_num) (by norm_num), a4],
    by rw [Pp 1 (by norm_num) (by norm_num), a5], by rw [Pp 2 (by norm_num) (by norm_num), a6],
    by rw [Pp 3 (by norm_num) (by norm_num), a7], by rw [Pp 4 (by norm_num) (by norm_num), a8],
    by rw [Pp 5 (by norm_num) (by norm_num), a9], by rw [Pp 6 (by norm_num) (by norm_num), a10],
    by rw [Pp 7 (by norm_num) (by norm_num), a11], by rw [Pp 8 (by norm_num) (by norm_num), a12],
    by rw [Pp 15 (by norm_num) (by norm_num), a15], by rw [Pp 36 (by norm_num) (by norm_num), a36],
    by rw [Pp 40 (by norm_num) (by norm_num), a40], by rw [Pp 45 (by norm_num) (by norm_num), a45],
    by rw [Pp 46 (by norm_num) (by norm_num), a46], by rw [Rr 0 (by norm_num), ar0], by rw [Rr 2 (by norm_num), ar2],
    by rw [Rr 4 (by norm_num), ar4], fun q => ?_, fun i => ?_, hq, hmin, fun bT' hbT' => ?_, fun i hi => ?_, ?_, hnb⟩
  · rw [fP (200 + q) (fun q' _ => by omega) (by omega), aP (200 + q) (by simp <;> omega)]; rfl
  · rw [fR (200 + i) (fun i' _ => by omega), aR (200 + i) (by simp <;> omega)]; rfl
  · have e46 : r2.core.ptrs 46 = bT := (Pp 46 (by norm_num) (by norm_num)).trans hbT
    rw [e46] at hbT'; subst hbT'
    refine ⟨by have := aI 0 (by simpa using hRT0); rw [add_zero] at this; rw [this, hI0],
      by rw [aI 1 (by simp; omega), hI1], fun ℓ r' => ?_, fun z hz => by rw [aI z hz]; exact hBd.2 z,
      fun z hz => ?_, fun z hz1 hz2 => ?_⟩
    · -- the sign cell lies in the window: a sign is nonzero, cells beyond `Y 2^t` keep their initial 0
      set y : ℤ := -(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r') with hy
      have hy0 : y < 0 := by have : (0 : ℤ) ≤ (ℓ : ℤ) * 2 ^ k + r' := by positivity
                             rw [hy]; (first | omega | linarith)
      have hyR : |y| ≤ RT := by
        by_contra hc; push Not at hc
        have hout := (run_mem_outside (pre (c0 : ℚ) 0) detTape Y (inputState P' τ)
          (inp_bounded P' τ Y (by rw [hY]; (first | omega | linarith)) (by rw [hY]; simp only [dpOf] at hdp0 ⊢; (first | omega | linarith)))
          (fun q c h => le_trans (lit_pre _ 0 q c h) (by rw [hY]; (first | omega | linarith))) hYpos t y
          (by (first | omega | linarith))).1
        rw [inp_mem_neg _ _ y hy0] at hout
        have := hSg ℓ r'
        rw [hout] at this
        exact signOf_ne_zero _ this.symm
      rw [aM y hyR]
      exact hSg ℓ r'
    · have hfar : RT < |z - bT| := by
        rw [lt_abs]; by_contra hc; push Not at hc; exact hz ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [aMo z hfar, w5 z (by intro h; rw [h] at hfar; simp at hfar; (first | omega | linarith)) (by
        rintro ⟨i, hi, h1', h2'⟩
        have : bT + 1 + (i : ℤ) * ((dpOf d : ℕ) : ℤ) + d ≤ bT + RT := by
          have := mul_le_mul_of_nonneg_right (show (i : ℤ) + 1 ≤ n by exact_mod_cast hi) hdp0
          have hdz : (d : ℤ) ≤ ((dpOf d : ℕ) : ℤ) := by exact_mod_cast hdd
          push_cast at hrowR this hdz ⊢; (first | omega | linarith)
        exact hz ⟨by have : (0 : ℤ) ≤ (i : ℤ) * ((dpOf d : ℕ) : ℤ) := by positivity
                     (first | omega | linarith), by (first | omega | linarith)⟩)]
    · have hfar : RT < |z - bT| := by
        rw [lt_abs]; by_contra hc; push Not at hc; exact hz1 ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [aIo z hfar, w6 z hz2 (by intro h; rw [h] at hfar; simp at hfar; (first | omega | linarith))
        (by intro h; rw [h] at hfar; simp at hfar; (first | omega | linarith))]
  · have hz : RT < |(64 + (i : ℤ)) - bT| := by
      have : (i : ℤ) < n := by exact_mod_cast hi
      have : (0 : ℤ) ≤ ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) := by positivity
      have : (0 : ℤ) ≤ ((dpOf d : ℕ) : ℤ) := by positivity
      rw [abs_sub_comm, abs_of_pos (by (first | omega | linarith))]; (first | omega | linarith)
    rw [aIo _ hz]; exact aRB i hi
  · intro v' hv' hvv c' hc'
    have hz : RT < |wB + ((v' * 16 ^ walkLen ε : ℕ) : ℤ) + (c' : ℤ) - bT| := by
      have : v' * 16 ^ walkLen ε + c' < dpOf d * 16 ^ walkLen ε := by
        have := Nat.mul_le_mul_right (16 ^ walkLen ε) (show v' + 1 ≤ dpOf d from hvv)
        rw [add_mul, one_mul] at this; omega
      have : ((v' * 16 ^ walkLen ε : ℕ) : ℤ) + c' < ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) := by exact_mod_cast this
      have : (0 : ℤ) ≤ ((dpOf d : ℕ) : ℤ) := by positivity
      rw [abs_sub_comm, abs_of_pos (by (first | omega | linarith))]; (first | omega | linarith)
    rw [aIo _ hz]; exact aW v' hv' hvv c' hc'

end DetANN.Thm11

-- ===== T11_TimeBd =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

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

/-- `p₀ ≤ 3n` on admissible parameters. -/
lemma p0_le (x : TI) (h : TAd c0 x) : (momentOrder x.N (2 ^ Nat.clog 2 x.d) : ℝ) ≤ 3 * x.n := by
  have := p0_le_3n x.N (2 ^ Nat.clog 2 x.d) x.n (by have := h.1; omega) h.2.2.2.2.2.1
    (two_pow_clog_le x.d x.n h.2.1 h.2.2.1)
  exact_mod_cast this

end Inst

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_stage_ar := @DetANN.Thm11.outer_pre_stage_ar
