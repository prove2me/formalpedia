-- Prove2me | Definitions.hex_0e.hex_5f.Def_CMatch_IMC
-- name    : CMatch_IMC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:39.334856+00:00
-- url     : https://prove2.me/theorems/0e5f6526-572a-5e5d-9584-78f1b9ce874c
-- title:
--   Catalytic matching: improvement search and Geelen local search
-- statement:
--   Completes the improvement search and verifies Geelen local search in freed catalyst words, reaching rank $2\nu$. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d1.hex_f9.Def_CMatch_IMA
import Definitions.hex_18.hex_be.Def_CMatch_IMB
import Definitions.hex_3d.hex_aa.Def_CMatch_OR

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR}
  {rf re ry rk ru : Reg} {ob rb : ℕ}
def II (x : List Bool) (w n : ℕ) (s0 : St NR) (rf re ry rk ru : Reg) (ob rb : ℕ) (sT : St NR) (i : ℕ)
    (s : St NR) : Prop :=
  FS x w (ModL (iList ob rf re ry rk ru) rb) sT s ∧ s.reg (fEb ob) = i * gN2 n ∧
  OutInv x s0.cat n (opar s0) (fun e' _ => Cov n i 0 e') rf re ry rk ru s
set_option maxHeartbeats 1000000 in
theorem iStep (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) (sT : St NR)
    (hTt : FS x w (ModTop rf re ry rk ru ob rb) s0 sT)
    (hr0 : sT.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank)
    (hN : sT.reg RDim = (opar s0).N) (hY : sT.reg RY = gY n) :
    ∀ i s, i < (opar s0).N → II x w n s0 rf re ry rk ru ob rb sT i s → s.reg (fI ob) = i →
      s.reg RDim = (opar s0).N →
      Terminates x w (iBody R ent1 rf re ry rk ru ob rb) s
        (fun s' => II x w n s0 rf re ry rk ru ob rb sT (i + 1) s' ∧ s'.reg (fI ob) = i ∧
          s'.reg RDim = (opar s0).N)
        (iBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w)) := by
  intro i s hi hII hiu hNs
  obtain ⟨hF, hEb, hO⟩ := hII
  have hob := hc.hob
  have hob2 := hc.hob2
  have hrb := hc.hrb
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have nS : ∀ j, j < 32 → ¬ Scr rb rTot (oR ob j) := by
    intro j hj; unfold Scr; rw [hv j hj]; simp only [rTot, rkScr, oScr]; omega
  have nSp : ∀ q : Reg, q.val < 64 → ¬ Scr rb rTot q := by
    intro q hq; unfold Scr; omega
  have hout := hc.hout
  have a1 := hout rf (by simp); have a2 := hout re (by simp); have a3 := hout ry (by simp)
  have a4 := hout rk (by simp); have a5 := hout ru (by simp)
  unfold Scr at a1 a2 a3 a4 a5
  have hNn : (opar s0).N ≤ gN2 n := by have := hc.hP.N_le; unfold gN2; omega
  have hil : ∀ r ∈ iList ob rf re ry rk ru, ModTop rf re ry rk ru ob rb r := by
    intro r hr
    simp only [iList, jList, yList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl)
    · exact Or.inl is5_RPe
    · exact Or.inl is5_RPi
    · exact Or.inl is5_RPy
    · exact Or.inl is5_RZf
    · exact Or.inl is5_RZu
    all_goals first
      | exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
      | exact Or.inr (Or.inl (by simp))
  have hFt := FS.top hTt hF hil
  have gI : ∀ q : Reg, (∀ r ∈ iList ob rf re ry rk ru, q.val ≠ r.val) → ¬ Scr rb rTot q →
      s.reg q = sT.reg q := fun q h1 h2 => hF.get h1 h2
  have hsR0 : s.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    exact (gI _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 3 (by norm_num))).trans hr0
  have hsY : s.reg RY = gY n := by
    rw [gI _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))]
    exact hY
  have hsN2 : s.reg RN2 = gN2 n := (globals_of_low (hc.low hFt) hc.hS.globals).2.1
  refine Terminates.mono (B := 1 + (((opar s0).N - 0 + 1) *
    (jBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w) + 2) + 1)) ?_
    (fun _ h => h) (by unfold iBodyCost; simp; omega)
  unfold iBody
  refine (Terminates.ops' [.clr (fJ ob)] s (fun s1 => s1 = setReg s (fJ ob) 0) (by simp [runOps, Op.sem])).seq
    (fun s1 h1 => ?_)
  subst h1
  have hF1 : FS x w (ModL [fJ ob] rb) s (setReg s (fJ ob) 0) :=
    (FS.refl _ hF.rok hF.hd).setReg (by simp [ModL]) (by positivity)
  have l1 : ∀ r ∈ [fJ ob], ModTop rf re ry rk ru ob rb r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hr]; exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
  have hF1t := FS.top hFt hF1 l1
  have ne5 : ∀ q : Reg, q.val ≠ ob + 5 → (setReg s (fJ ob) 0).reg q = s.reg q := by
    intro q hq; apply setReg_reg_ne; intro h; rw [h, hv 5 (by norm_num)] at hq; exact hq rfl
  have hJl := Terminates.forUp2 (x := x) (w := w) (i := fJ ob) (n := RDim)
    (body := jBody R ent1 rf re ry rk ru ob rb)
    (JI x w n s0 rf re ry rk ru ob rb (setReg s (fJ ob) 0) i) (opar s0).N
    (jBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w))
    (by have := hF.rok RDim; rw [hNs] at this; exact this)
    (by intro h; have := congrArg Fin.val h; rw [hv 5 (by norm_num)] at this; simp at this; omega)
    (by
      intro k s' hk hI' _
      obtain ⟨hF', hO'⟩ := hI'
      refine ⟨hF'.setReg (by simp [ModL, jList]) (by have := hF.rok RDim; rw [hNs] at this; omega),
        hO'.mono (fun e y h _ _ _ => Or.inl h) ?_⟩
      intro q hq
      apply setReg_reg_ne
      intro h; have := (hout q hq).2.1; rw [h] at this; exact this (oR_scr (by norm_num) hob2))
    (jStep hc (setReg s (fJ ob) 0) i hF1t hi
      (by rw [ne5 _ (by rw [hv 4 (by norm_num)]; omega)]; exact hiu)
      (by rw [ne5 _ (by rw [hv 6 (by norm_num)]; omega)]; exact hEb)
      ((ne5 _ (by rw [hv 3 (by norm_num)]; omega)).trans hsR0)
      (by rw [ne5 _ (by simp; omega)]; exact hNs)
      (by rw [ne5 _ (by simp; omega)]; exact hsY))
    0 (setReg s (fJ ob) 0) (Nat.zero_le _)
    ⟨FS.refl _ hF1.rok hF1.hd, hO.mono (fun e' _ h _ _ _ => Or.inl h) (fun q hq => by
      rw [ne5 q (by have := (hout q hq).2.1; unfold Scr at this; omega)])⟩
    (by simp) (by rw [ne5 _ (by simp; omega)]; exact hNs)
  refine (hJl.mono (fun s' h => h) le_rfl).seq (fun s2 h2 => ?_)
  obtain ⟨⟨hF2, hO2⟩, hJ2, hN2⟩ := h2
  have hFjl : FS x w (ModL (jList ob rf re ry rk ru) rb) s s2 :=
    (hF1.mono (ModL_sub (by simp [jList, yList]))).trans hF2
  have g2 : ∀ q : Reg, (∀ r ∈ jList ob rf re ry rk ru, q.val ≠ r.val) → ¬ Scr rb rTot q →
      s2.reg q = s.reg q := fun q h1 h2 => hFjl.get h1 h2
  have hN2' : (gN2 n) * (gN2 n) < 2 ^ w := gN2_sq_lt hc.hS.2.2.2.2.2.2
  refine (Terminates.ops' [.add (fEb ob) RN2] s2 (fun s3 => s3 = setReg s2 (fEb ob) ((i + 1) * gN2 n))
    ?_).mono (fun _ h => h) le_rfl |>.mono ?_ le_rfl
  · have e1 : s2.reg (fEb ob) = i * gN2 n := by
      rw [g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 6 (by norm_num))]; exact hEb
    have e2 : s2.reg RN2 = gN2 n := by
      rw [g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))]; exact hsN2
    simp only [runOps, List.foldl, Op.sem, e1, e2]
    congr 1
    have : (i + 1) * gN2 n ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
  rintro s3 rfl
  have hF3 : FS x w (ModL [fEb ob] rb) s2 (setReg s2 (fEb ob) ((i + 1) * gN2 n)) :=
    (FS.refl _ hF2.rok hF2.hd).setReg (by simp [ModL]) (by
      have : (i + 1) * gN2 n ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
      omega)
  have ne6 : ∀ q : Reg, q.val ≠ ob + 6 → (setReg s2 (fEb ob) ((i + 1) * gN2 n)).reg q = s2.reg q := by
    intro q hq; apply setReg_reg_ne; intro h; rw [h, hv 6 (by norm_num)] at hq; exact hq rfl
  refine ⟨⟨hF.trans (hFjl.mono (ModL_sub (fun r hr => List.mem_append_left _ hr)) |>.trans (hF3.mono (ModL_sub (by simp [iList])))),
    by simp, hO2.mono ?_ (fun q hq => by
      rw [ne6 q (by have := (hout q hq).2.1; unfold Scr at this; omega)])⟩, ?_, ?_⟩
  · rintro e' y' ⟨i', j', hj', rfl, hlt⟩ hval _ _
    left
    rcases hlt with h | ⟨_, h⟩
    · rcases Nat.lt_or_ge i' i with h2 | h2
      · exact ⟨i', j', hj', rfl, Or.inl h2⟩
      · have : i' = i := by omega
        subst this
        exact ⟨i', j', hj', rfl, Or.inr ⟨rfl, (validPos_eq hNn hj' rfl hval).2.1⟩⟩
    · omega
  · rw [ne6 _ (by rw [hv 4 (by norm_num)]; omega),
      g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 4 (by norm_num))]; exact hiu
  · rw [ne6 _ (by simp; omega)]; exact hN2
set_option linter.unusedSimpArgs false in
theorem fOps0_vals (rf : Reg) (ob : ℕ) (hob : 64 ≤ ob) (hob2 : ob + 32 ≤ NR) (hr1 : 64 ≤ rf.val)
    (hr2 : rf.val < ob ∨ ob + 32 ≤ rf.val) (s : St NR) :
    (runOps x w (fOps0 rf ob) s).reg (fSvPi ob) = s.reg RPi ∧
    (runOps x w (fOps0 rf ob) s).reg (fSvPy ob) = s.reg RPy ∧
    (runOps x w (fOps0 rf ob) s).reg (fSvZu ob) = s.reg RZu ∧
    (runOps x w (fOps0 rf ob) s).reg rf = 0 := by
  have n1 : fSvPy ob ≠ fSvPi ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
  have n2 : fSvZu ob ≠ fSvPi ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
  have n3 : fSvZu ob ≠ fSvPy ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
  have rr : ∀ k, k < 32 → rf ≠ oR ob k := by
    intro k hk h; have := congrArg Fin.val h; rw [oR_val' hob2 hk] at this; omega
  have r1 : rf ≠ fSvPi ob := rr 0 (by norm_num)
  have r2 : rf ≠ fSvPy ob := rr 1 (by norm_num)
  have r3 : rf ≠ fSvZu ob := rr 2 (by norm_num)
  have l1 : fSvPi ob ≠ RPy := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have l2 : fSvPi ob ≠ RZu := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have l3 : fSvPy ob ≠ RZu := oR_ne_lo hob hob2 (by norm_num) (by simp)
  simp [fOps0, runOps_cons, runOps_nil, Op.sem, setReg_reg, n1, n2, n3, r1, r2, r3, l1, l2, l3,
    Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm r1, Ne.symm r2, Ne.symm r3, Ne.symm l1, Ne.symm l2,
    Ne.symm l3]
set_option linter.unusedSimpArgs false in
theorem fOpsEnd_vals (ob : ℕ) (hob : 64 ≤ ob) (hob2 : ob + 32 ≤ NR) (s : St NR) :
    (runOps x w (fOpsEnd ob) s).reg RPe = 0 ∧ (runOps x w (fOpsEnd ob) s).reg RZf = 0 ∧
    (runOps x w (fOpsEnd ob) s).reg RPi = s.reg (fSvPi ob) ∧
    (runOps x w (fOpsEnd ob) s).reg RPy = s.reg (fSvPy ob) ∧
    (runOps x w (fOpsEnd ob) s).reg RZu = s.reg (fSvZu ob) := by
  have a1 : fSvPi ob ≠ RPe := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have a2 : fSvPi ob ≠ RZf := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have b1 : fSvPy ob ≠ RPe := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have b2 : fSvPy ob ≠ RZf := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have b3 : fSvPy ob ≠ RPi := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have d1 : fSvZu ob ≠ RPe := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have d2 : fSvZu ob ≠ RZf := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have d3 : fSvZu ob ≠ RPi := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have d4 : fSvZu ob ≠ RPy := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have c1 : RPe ≠ RZf := by decide
  have c2 : RPe ≠ RPi := by decide
  have c3 : RPe ≠ RPy := by decide
  have c4 : RPe ≠ RZu := by decide
  have c5 : RZf ≠ RPi := by decide
  have c6 : RZf ≠ RPy := by decide
  have c7 : RZf ≠ RZu := by decide
  have c8 : RPi ≠ RPy := by decide
  have c9 : RPi ≠ RZu := by decide
  have c10 : RPy ≠ RZu := by decide
  simp [fOpsEnd, runOps_cons, runOps_nil, Op.sem, setReg_reg, a1, a2, b1, b2, b3, d1, d2, d3, d4,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, Ne.symm a1, Ne.symm a2, Ne.symm b1, Ne.symm b2, Ne.symm b3,
    Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm c4,
    Ne.symm c5, Ne.symm c6, Ne.symm c7, Ne.symm c8, Ne.symm c9, Ne.symm c10]
theorem is5_cases {q : Reg} (h : Is5 q) : q = RPe ∨ q = RPi ∨ q = RPy ∨ q = RZf ∨ q = RZu := by
  unfold Is5 at h
  rcases h with h | h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; left; exact Fin.ext h
  · right; right; right; right; exact Fin.ext h
set_option maxHeartbeats 1000000 in
theorem findImpI_spec (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) :
    Terminates x w (findImpI R ent1 rf re ry rk ru ob rb) s0
      (fun s' => ImpOut x s0.cat n (opar s0) (s'.reg rf) (s'.reg re) (s'.reg ry) (s'.reg rk) (s'.reg ru) ∧
        (∀ q, q ∉ [rf, re, ry, rk, ru] → ¬ Scr ob 32 q → ¬ Scr rb rTot q → s'.reg q = s0.reg q) ∧
        s'.cat = s0.cat ∧ s'.out = s0.out ∧ RegOK w s' ∧ HeadsOK x s')
      (findCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w)) := by
  have hob := hc.hob
  have hob2 := hc.hob2
  have hrb := hc.hrb
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have nS : ∀ j, j < 32 → ¬ Scr rb rTot (oR ob j) := by
    intro j hj; unfold Scr; rw [hv j hj]; simp only [rTot, rkScr, oScr]; omega
  have nSp : ∀ q : Reg, q.val < 64 → ¬ Scr rb rTot q := by
    intro q hq; unfold Scr; omega
  have hout := hc.hout
  obtain ⟨of1, of1'⟩ := hc.outR (q := rf) (by simp)
  obtain ⟨of2, of2'⟩ := hc.outR (q := re) (by simp)
  obtain ⟨of3, of3'⟩ := hc.outR (q := ry) (by simp)
  obtain ⟨of4, of4'⟩ := hc.outR (q := rk) (by simp)
  obtain ⟨of5, of5'⟩ := hc.outR (q := ru) (by simp)
  have hS := hc.hS
  have hpe0 : s0.reg RPe = 0 := hc.hpe
  have hzf0 : s0.reg RZf = 0 := hc.hzf
  have hNn : (opar s0).N ≤ gN2 n := by have := hc.hP.N_le; unfold gN2; omega
  have hNw : (opar s0).N < 2 ^ w := by
    have h1 := hS.rok RDim; exact h1
  have hYw : gY n < 2 ^ w := by
    have := B_lt_w hS.2.2.2.2.2.2; have := gY_le_B n; omega
  have hN0 : s0.reg RDim = (opar s0).N := rfl
  have hY0 : s0.reg RY = gY n := hS.globals.2.2.2.2.2.2.2.2.2.1
  have hpy0 : s0.reg RPy ≤ 2 ^ gB n := hc.hP.2.2.2.2.2.2.2.2.2.2
  unfold findImpI
  refine Terminates.mono (B := 4 + (RCost x w n s0 + (2 + (((opar s0).N - 0 + 1) *
    (iBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w) + 2) + 5)))) ?_
    (fun _ h => h) (by unfold findCost; simp only [Nat.sub_zero]; omega)
  refine (Terminates.ops' (fOps0 rf ob) s0 (fun s1 => FS x w (ModL [fSvPi ob, fSvPy ob, fSvZu ob, rf] rb) s0 s1 ∧
      s1.reg (fSvPi ob) = s0.reg RPi ∧ s1.reg (fSvPy ob) = s0.reg RPy ∧ s1.reg (fSvZu ob) = s0.reg RZu ∧
      s1.reg rf = 0) ?_).seq (fun s1 h1 => ?_)
  · refine ⟨FS.opsL _ hS.rok hS.heads ?_, fOps0_vals rf ob hob hob2 of1 of1' s0⟩
    intro o ho; simp only [fOps0, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
  obtain ⟨hF1, h1a, h1b, h1c, h1f⟩ := h1
  have hl1 : ∀ r ∈ [fSvPi ob, fSvPy ob, fSvZu ob, rf], ModTop rf re ry rk ru ob rb r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
    · exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
    · exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
    · exact Or.inr (Or.inl (by simp))
  have hF1t := FS.top (FS.refl _ hS.rok hS.heads) hF1 hl1
  have g1 : ∀ q : Reg, (∀ r ∈ [fSvPi ob, fSvPy ob, fSvZu ob, rf], q.val ≠ r.val) → ¬ Scr rb rTot q →
      s1.reg q = s0.reg q := fun q h1 h2 => hF1.get h1 h2
  have e1 : ∀ q : Reg, q.val < 64 → s1.reg q = s0.reg q := fun q hq => g1 q (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp q hq)
  refine (hc.rank hF1t (by rw [e1 _ (by simp)]; omega) (by rw [e1 _ (by simp)]; omega)
    (by rw [e1 _ (by simp)]; exact hpy0) (k := 3) (by norm_num)).seq (fun s2 h2 => ?_)
  obtain ⟨h2v, hF2⟩ := h2
  rw [e1 RPe (by simp), e1 RPi (by simp), e1 RPy (by simp), e1 RZf (by simp), e1 RZu (by simp),
    hpe0, hzf0, M1_mkP0 x s0.cat n (opar s0) hc.hpe hc.hzf] at h2v
  have hF2t : FS x w (ModTop rf re ry rk ru ob rb) s0 s2 :=
    FS.top hF1t hF2 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rw [hr]; exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2))))
  have g12 : ∀ q : Reg, (∀ r ∈ [fSvPi ob, fSvPy ob, fSvZu ob, rf, fR0 ob], q.val ≠ r.val) →
      ¬ Scr rb rTot q → s2.reg q = s0.reg q := by
    intro q h1 h2
    rw [hF2.get (fun r hr => h1 r (List.mem_append_right [fSvPi ob, fSvPy ob, fSvZu ob, rf] hr)) h2,
      g1 q (fun r hr => h1 r (List.mem_append_left [fR0 ob] hr)) h2]
  refine (Terminates.ops' [.clr (fI ob), .clr (fEb ob)] s2 (fun s3 => FS x w (ModL [fI ob, fEb ob] rb) s2 s3 ∧
      s3.reg (fI ob) = 0 ∧ s3.reg (fEb ob) = 0) ?_).seq (fun s3 h3 => ?_)
  · refine ⟨FS.opsL _ hF2.rok hF2.hd ?_, ?_⟩
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp [RegOp, ModL]
    · have n1 : fEb ob ≠ fI ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
      simp [runOps_cons, runOps_nil, Op.sem, setReg_reg, n1, Ne.symm n1]
  obtain ⟨hF3, h3i, h3e⟩ := h3
  have hF3t : FS x w (ModTop rf re ry rk ru ob rb) s0 s3 :=
    FS.top hF2t hF3 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with h | h <;> rw [h] <;>
                          exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2))))
  have g3 : ∀ q : Reg, (∀ r ∈ [fSvPi ob, fSvPy ob, fSvZu ob, rf, fR0 ob], q.val ≠ r.val) →
      (∀ r ∈ [fI ob, fEb ob], q.val ≠ r.val) → ¬ Scr rb rTot q → s3.reg q = s0.reg q := by
    intro q h1 h1' h2
    rw [hF3.get h1' h2, g12 q h1 h2]
  have h3r0 : s3.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank :=
    (hF3.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 3 (by norm_num))).trans h2v
  have h3N : s3.reg RDim = (opar s0).N := (g3 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))).trans hN0
  have h3Y : s3.reg RY = gY n := (g3 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))).trans hY0
  have h3f : s3.reg rf = 0 := by
    rw [hF3.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (hout rf (by simp)).2.2, hF2.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (hout rf (by simp)).2.2]; exact h1f
  have hIl := Terminates.forUp2 (x := x) (w := w) (i := fI ob) (n := RDim)
    (body := iBody R ent1 rf re ry rk ru ob rb)
    (II x w n s0 rf re ry rk ru ob rb s3) (opar s0).N
    (iBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w))
    hNw
    (by intro h; have := congrArg Fin.val h; rw [hv 4 (by norm_num)] at this; simp at this; omega)
    (by
      intro k s' hk hI' _
      obtain ⟨hF', hE', hO'⟩ := hI'
      refine ⟨hF'.setReg (by simp [ModL, iList]) (by omega), ?_, hO'.mono (fun e y h _ _ _ => Or.inl h) ?_⟩
      · rw [setReg_reg_ne _ _ (oR_ne hob2 (by norm_num) (by norm_num) (by norm_num))]; exact hE'
      · intro q hq
        apply setReg_reg_ne
        intro h; have := (hout q hq).2.1; rw [h] at this; exact this (oR_scr (by norm_num) hob2))
    (iStep hc s3 hF3t h3r0 h3N h3Y)
    0 s3 (Nat.zero_le _)
    ⟨FS.refl _ hF3.rok hF3.hd, by rw [h3e]; simp,
      Or.inl ⟨h3f, fun e y ⟨i', j', _, _, h⟩ => by omega⟩⟩
    h3i h3N
  refine (hIl.mono (fun s' h => h) le_rfl).seq (fun s4 h4 => ?_)
  obtain ⟨⟨hF4, _, hO4⟩, _, _⟩ := h4
  have hl4 : ∀ r ∈ iList ob rf re ry rk ru, ModTop rf re ry rk ru ob rb r := by
    intro r hr
    simp only [iList, jList, yList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) |
      (h | h | h | h | h)) | (h | h) <;> rw [h]
    · exact Or.inl is5_RPe
    · exact Or.inl is5_RPi
    · exact Or.inl is5_RPy
    · exact Or.inl is5_RZf
    · exact Or.inl is5_RZu
    all_goals first
      | exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
      | exact Or.inr (Or.inl (by simp))
  have hF4t := FS.top hF3t hF4 hl4
  refine (Terminates.ops' (fOpsEnd ob) s4 (fun s5 => FS x w (ModL [RPe, RZf, RPi, RPy, RZu] rb) s4 s5 ∧
      s5.reg RPe = 0 ∧ s5.reg RZf = 0 ∧ s5.reg RPi = s4.reg (fSvPi ob) ∧ s5.reg RPy = s4.reg (fSvPy ob) ∧
      s5.reg RZu = s4.reg (fSvZu ob)) ?_).mono (fun _ h => h) le_rfl |>.mono ?_ le_rfl
  · refine ⟨FS.opsL _ hF4.rok hF4.hd ?_, fOpsEnd_vals ob hob hob2 s4⟩
    intro o ho; simp only [fOpsEnd, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
  rintro s5 ⟨hF5, h5pe, h5zf, h5pi, h5py, h5zu⟩
  have hF5t : FS x w (ModTop rf re ry rk ru ob rb) s0 s5 :=
    FS.top hF4t hF5 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with h | h | h | h | h <;> rw [h]
                        · exact Or.inl is5_RPe
                        · exact Or.inl is5_RZf
                        · exact Or.inl is5_RPi
                        · exact Or.inl is5_RPy
                        · exact Or.inl is5_RZu)
  have sv0 : s4.reg (oR ob 0) = s1.reg (oR ob 0) := by
    rw [hF4.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 0 (by norm_num)), hF3.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 0 (by norm_num)),
      hF2.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 0 (by norm_num))]
  have sv1 : s4.reg (oR ob 1) = s1.reg (oR ob 1) := by
    rw [hF4.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 1 (by norm_num)), hF3.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 1 (by norm_num)),
      hF2.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 1 (by norm_num))]
  have sv2 : s4.reg (oR ob 2) = s1.reg (oR ob 2) := by
    rw [hF4.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 2 (by norm_num)), hF3.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 2 (by norm_num)),
      hF2.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 2 (by norm_num))]
  have gO : ∀ q ∈ [rf, re, ry, rk, ru], s5.reg q = s4.reg q := by
    intro q hq
    exact hF5.get (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have := (hout q hq).1
      rcases hr with h | h | h | h | h <;> rw [h] <;> simp <;> omega) (hout q hq).2.2
  refine ⟨?_, ?_, hF5t.cat, hF5t.out, hF5t.rok, hF5t.hd⟩
  · rw [gO rf (by simp), gO re (by simp), gO ry (by simp), gO rk (by simp), gO ru (by simp)]
    rcases hO4 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      exact ⟨h0, fun e y hval h1y hyY => h1 e y (validPos_cov hNn hval) hval h1y hyY⟩
    · right; exact ⟨h0, h1⟩
  · intro q hq1 hq2 hq3
    by_cases h5 : Is5 q
    · rcases is5_cases h5 with rfl | rfl | rfl | rfl | rfl
      · rw [h5pe, hpe0]
      · rw [h5pi, sv0, h1a]
      · rw [h5py, sv1, h1b]
      · rw [h5zf, hzf0]
      · rw [h5zu, sv2, h1c]
    · apply hF5t.fr
      rintro (h | h | h | h)
      · exact h5 h
      · exact hq1 h
      · exact hq2 h
      · exact hq3 h
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl.ImB
open CatalyticMatching.Impl CatalyticMatching.General
theorem bitsVal_of_bits : ∀ (len a v : ℕ) (c : List Bool),
    (∀ i, i < len → c.getD (a + i) false = v.testBit i) → bitsVal c a len = v % 2 ^ len
  | 0, a, v, c, _ => by simp [bitsVal_zero, Nat.mod_one]
  | len + 1, a, v, c, h => by
    rw [bitsVal_succ, bitsVal_of_bits len (a + 1) (v / 2) c (fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by ring, h (i + 1) (by omega), Nat.testBit_div_two])]
    have h0 := h 0 (by omega)
    simp only [add_zero, Nat.testBit_zero] at h0
    rw [pow_succ', Nat.mod_mul, h0]
    have : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hv : v % 2 = 1 <;> simp [hv] <;> omega
theorem getD_bitsSet (c : List Bool) (a len v i : ℕ) :
    (bitsSet c a len v).getD i false =
      if a ≤ i ∧ i < a + len ∧ i < c.length then v.testBit (i - a) else c.getD i false := by
  unfold bitsSet
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i < c.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    by_cases h : a ≤ i ∧ i < a + len
    · simp [h, hi]
    · rw [if_neg h, if_neg (by tauto)]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_none, Option.getD_none]
    rw [if_neg (by omega)]
theorem getD_bitsSet_out (c : List Bool) (a len v i : ℕ) (h : i < a ∨ a + len ≤ i) :
    (bitsSet c a len v).getD i false = c.getD i false := by
  rw [getD_bitsSet, if_neg (by omega)]
theorem getD_bitsSet_in (c : List Bool) (a len v i : ℕ) (h1 : a ≤ i) (h2 : i < a + len)
    (h3 : i < c.length) : (bitsSet c a len v).getD i false = v.testBit (i - a) := by
  rw [getD_bitsSet, if_pos ⟨h1, h2, h3⟩]
theorem bitsVal_congr (c c' : List Bool) (a len : ℕ)
    (h : ∀ i, i < len → c.getD (a + i) false = c'.getD (a + i) false) :
    bitsVal c a len = bitsVal c' a len := by
  unfold bitsVal
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]
theorem bitsVal_bitsSet (c : List Bool) (a len v : ℕ) (h : a + len ≤ c.length) :
    bitsVal (bitsSet c a len v) a len = v % 2 ^ len :=
  bitsVal_of_bits len a v _ (fun i hi => by
    rw [getD_bitsSet_in c a len v (a + i) (by omega) (by omega) (by omega)]
    congr 1; omega)
theorem bitsVal_bitsSet_out (c : List Bool) (a len v b blen : ℕ) (h : b + blen ≤ a ∨ a + len ≤ b) :
    bitsVal (bitsSet c a len v) b blen = bitsVal c b blen :=
  bitsVal_congr _ _ _ _ (fun i hi => getD_bitsSet_out c a len v (b + i) (by omega))
end CatalyticMatching.Impl.ImB
namespace CatalyticMatching.Impl
open CatalyticMatching.General ImB
abbrev fAddr (P : OPar) (e : ℕ) : ℕ := P.sb + e * P.st
theorem field_disj {P : OPar} (hsw : P.sw ≤ P.st) {e e' : ℕ} (h : e ≠ e') :
    fAddr P e + P.sw ≤ fAddr P e' ∨ fAddr P e' + P.sw ≤ fAddr P e := by
  unfold fAddr
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · left
    have : (e + 1) * P.st ≤ e' * P.st := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this; omega
  · right
    have : (e' + 1) * P.st ≤ e * P.st := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this; omega
theorem field_write (P : OPar) (hsw : P.sw ≤ P.st) (c : List Bool) (e y : ℕ)
    (hlen : fAddr P e + P.sw ≤ c.length) (hy : y < 2 ^ P.sw) (e' : ℕ) :
    bitsVal (bitsSet c (fAddr P e) P.sw y) (fAddr P e') P.sw =
      if e' = e then y else bitsVal c (fAddr P e') P.sw := by
  split_ifs with h
  · subst h; rw [bitsVal_bitsSet _ _ _ _ hlen, Nat.mod_eq_of_lt hy]
  · exact bitsVal_bitsSet_out _ _ _ _ _ _ (field_disj hsw (Ne.symm h)).symm
def InSrc (n : ℕ) (P : OPar) (i : ℕ) : Prop :=
  ∃ e, e < gS n ∧ P.sb + e * P.st ≤ i ∧ i < P.sb + e * P.st + P.sw
theorem onlySrc_iff {n : ℕ} {P : OPar} {c c' : List Bool} :
    OnlySrc n P c c' ↔ c'.length = c.length ∧ ∀ i, ¬ InSrc n P i → c'.getD i false = c.getD i false := by
  unfold OnlySrc InSrc
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => h2 i (fun e he h => hi ⟨e, he, h⟩)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => h2 i (fun ⟨e, he, h⟩ => hi e he h)⟩
theorem onlySrc_refl (n : ℕ) (P : OPar) (c : List Bool) : OnlySrc n P c c :=
  onlySrc_iff.mpr ⟨rfl, fun _ _ => rfl⟩
theorem onlySrc_trans {n : ℕ} {P : OPar} {c1 c2 c3 : List Bool} (h1 : OnlySrc n P c1 c2)
    (h2 : OnlySrc n P c2 c3) : OnlySrc n P c1 c3 := by
  rw [onlySrc_iff] at *
  exact ⟨h2.1.trans h1.1, fun i hi => (h2.2 i hi).trans (h1.2 i hi)⟩
theorem onlySrc_write {n : ℕ} (P : OPar) (c : List Bool) {e : ℕ} (he : e < gS n) (y : ℕ) :
    OnlySrc n P c (bitsSet c (fAddr P e) P.sw y) := by
  rw [onlySrc_iff]
  refine ⟨bitsSet_length _ _ _ _, fun i hi => getD_bitsSet_out _ _ _ _ _ ?_⟩
  by_contra h
  exact hi ⟨e, he, by unfold fAddr at h; omega, by unfold fAddr at h; omega⟩
theorem keepM_onlySrc {n : ℕ} {P : OPar} {c c' : List Bool} (hSD : SrcDisjoint n P)
    (h : OnlySrc n P c c') (i j : ℕ) (hij : min i j * gN2 n + max i j < gS n) :
    keepM c' (gN2 n) P i j = keepM c (gN2 n) P i j := by
  unfold keepM
  by_cases hmf : P.mf = 0
  · simp [hmf]
  · congr 1
    rw [onlySrc_iff] at h
    apply h.2
    rintro ⟨e, he, h1, h2⟩
    exact hSD.2 hmf e _ he hij ⟨h1, h2⟩
theorem aV_val {n : ℕ} {P : OPar} (hpe : P.pe = 0) (hsp : P.sp = 0) (c : List Bool) (a b : ℕ) :
    aV c (gN2 n) P a b = bitsVal c (fAddr P (a * gN2 n + b)) P.sw := by
  simp [aV, srcV, hpe, hsp, fAddr]
theorem M1_write {x : List Bool} {n : ℕ} (P : OPar) (hpe : P.pe = 0) (hsp : P.sp = 0)
    (hSD : SrcDisjoint n P) (hNn : P.N ≤ gN2 n) (c : List Bool) {e y : ℕ} (he : e < gS n)
    (hlen : fAddr P e + P.sw ≤ c.length) (hy : y < 2 ^ P.sw) :
    M1 x (bitsSet c (fAddr P e) P.sw y) n P = M1 x c n (P.pert e y) := by
  have hkeep : ∀ i j : ℕ, i < P.N → j < P.N →
      keepM (bitsSet c (fAddr P e) P.sw y) (gN2 n) P i j = keepM c (gN2 n) (P.pert e y) i j := by
    intro i j hi hj
    rw [keepM_onlySrc hSD (onlySrc_write P c he y) i j ?_]
    · rfl
    · have : min i j < gN2 n := by omega
      have : max i j < gN2 n := by omega
      unfold gS
      calc min i j * gN2 n + max i j < (min i j + 1) * gN2 n := by rw [Nat.succ_mul]; omega
        _ ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
  have hav : ∀ a b : ℕ, aV (bitsSet c (fAddr P e) P.sw y) (gN2 n) P a b = aV c (gN2 n) (P.pert e y) a b := by
    intro a b
    rw [aV_val hpe hsp, field_write P hSD.1 c e y hlen hy]
    simp only [aV, OPar.pert, ne_eq, one_ne_zero, not_false_eq_true, true_and, srcV, hsp, add_zero]
  ext i j
  simp only [M1, matOf, Matrix.map_apply, Matrix.of_apply]
  congr 1
  unfold tutteZ adjM
  have hk := hkeep i j i.isLt j.isLt
  simp only [OPar.pert] at hk ⊢
  rw [hk, hav, hav]
  rfl
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def aQI (cat : List Bool) (n m : ℕ) (P : OPar) : Fin m → Fin m → ℚ :=
  fun i j => (aV cat (gN2 n) P i.val j.val : ℚ)
theorem aQI_pert (cat : List Bool) (n m : ℕ) (P : OPar) (hpe : P.pe = 0) (hm : m ≤ gN2 n)
    (i j : Fin m) (y : ℕ) :
    aQI cat n m (P.pert (i.val * gN2 n + j.val) y) = upd (aQI cat n m P) i j (y : ℚ) := by
  funext p q
  simp only [aQI, upd, aV, OPar.pert, hpe, ne_eq, one_ne_zero, not_false_eq_true, true_and,
    not_true_eq_false, false_and, if_false]
  by_cases h : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg]
    intro he
    apply h
    have hq : q.val < gN2 n := by omega
    have hj : j.val < gN2 n := by omega
    have h1 : p.val = i.val := by
      have e1 : (q.val + p.val * gN2 n) / gN2 n = (j.val + i.val * gN2 n) / gN2 n := by
        rw [Nat.add_comm q.val, Nat.add_comm j.val, he]
      rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hj, zero_add, zero_add] at e1
    have h2 : q.val = j.val := by rw [h1] at he; omega
    exact ⟨Fin.ext h1, Fin.ext h2⟩
theorem M1_eq_tmatK (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool)
    (d sb st sw sp pe pi py zu mf mb mst wb wst ww md mi mj : ℕ) (hx : x = graphBits G) (hpe : pe ≤ 1) :
    M1 x cat n ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ =
      tmat (kG G d (keepM cat (gN2 n) ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩))
        (aQI cat n (n + d) ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩) := by
  have h := hB G x cat ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ rfl hx hpe
  simp only [ne_eq, not_true_eq_false, false_and, dite_false] at h
  exact h
theorem adjM_of_kG {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar) (hd : P.N = n + P.d)
    (i j : Fin (n + P.d)) (h : (kG G P.d (keepM cat (gN2 n) P)).Adj i j) :
    adjM (graphBits G) cat n (gN2 n) P i.val j.val = true := by
  unfold adjM
  rw [Bool.and_eq_true, Orx.adjX_graphBits G P.d i.val j.val i.isLt j.isLt]
  obtain ⟨h1, h2⟩ := h
  rw [Orx.keepM_minmax] at h2
  exact ⟨by simpa using h1, h2⟩
theorem gls_rank (hB : Bridge1) (hGL : GeelenLocalOpt) {n : ℕ} (G : SimpleGraph (Fin n))
    (x cat : List Bool) (P : OPar) (hx : x = graphBits G) (hN : P.N = n + P.d) (hdn : P.d ≤ n)
    (hpe : P.pe = 0) (hzf : P.zf = 0) (hno : NoImp x cat n P) :
    (M1 x cat n P).rank = 2 * matchingNumber (kG G P.d (keepM cat (gN2 n) P)) := by
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  simp only at hN hdn hpe hzf ⊢
  subst hN hzf hpe
  have hm : n + d ≤ gN2 n := by unfold gN2; omega
  have hY : n + d ≤ gY n := by unfold gY gN2; omega
  rw [M1_eq_tmatK hB G x cat d sb st sw sp 0 pi py zu mf mb mst wb wst ww md mi mj hx (by omega)]
  apply hGL _ _ (gY n) hY
  intro I J hIJ hadj y hy1 hy2 himp
  have hv : ValidPos x cat n ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩
      (I.val * gN2 n + J.val) := by
    refine ⟨I.val, J.val, hIJ, J.isLt, rfl, ?_⟩
    subst hx
    exact adjM_of_kG G cat ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩
      rfl I J hadj
  apply hno _ y hv hy1 hy2
  have h1 := M1_eq_tmatK hB G x cat d sb st sw sp 1 (I.val * gN2 n + J.val) y zu mf mb mst wb wst ww md mi mj
    hx le_rfl
  change @Improves (n + d) _ _
  rw [M1_eq_tmatK hB G x cat d sb st sw sp 0 pi py zu mf mb mst wb wst ww md mi mj hx (by omega)]
  have h2 := aQI_pert cat n (n + d) ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩
    rfl hm I J y
  simp only [OPar.pert] at h1 h2 ⊢
  rw [h1, h2]
  exact himp
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
abbrev gF (tb : ℕ) : Reg := oR tb 32
abbrev gE (tb : ℕ) : Reg := oR tb 33
abbrev gYv (tb : ℕ) : Reg := oR tb 34
abbrev gKk (tb : ℕ) : Reg := oR tb 35
abbrev gUu (tb : ℕ) : Reg := oR tb 36
abbrev gC (tb : ℕ) : Reg := oR tb 37
abbrev gA (tb : ℕ) : Reg := oR tb 38
abbrev gT (tb : ℕ) : Reg := oR tb 39
def gInitBody (L : LibOps) (tb : ℕ) : Prog NR :=
  .seq (L.mul (gA tb) (gC tb) RSt (tb + 56))
    (.seq (ops [.add (gA tb) RSb, .clr (gT tb), .inc (gT tb)]) (L.writeBits (gA tb) RSw (gT tb) (tb + 56)))
def gWrite (L : LibOps) (tb : ℕ) : Prog NR :=
  .seq (L.mul (gA tb) (gE tb) RSt (tb + 56))
    (.seq (ops [.add (gA tb) RSb]) (L.writeBits (gA tb) RSw (gYv tb) (tb + 56)))
def gFind (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  findImpI R ent1 (gF tb) (gE tb) (gYv tb) (gKk tb) (gUu tb) tb (tb + 64)
def glsP (L : LibOps) (R : RankOps) (ent1 : EntCode) (out : Reg) (tb : ℕ) : Prog NR :=
  .seq (ops [.clr (gC tb)]) (.seq (forUp (gC tb) RS (gInitBody L tb))
    (.seq (gFind R ent1 tb) (.seq (.loop (.neg (.zero (gF tb))) (.seq (gWrite L tb) (gFind R ent1 tb)))
      (R.rank ent1 oScr out (tb + 64)))))
structure GC (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (x : List Bool) (w n : ℕ)
    (s0 : St NR) (tb : ℕ) : Prop where
  hL : LibOK L
  hE : EngOK E
  hR : RankOK E R
  hO : OracleOK ent1 ent2
  hCB : CharpolyRevBound
  hRV : RankViaCharpolyRev
  hS : StdPre x w n s0
  hP : OParOK n w (opar s0)
  hpe : (opar s0).pe = 0
  hzf : (opar s0).zf = 0
  hsp : (opar s0).sp = 0
  hsw : gLg n ≤ (opar s0).sw
  hSD : SrcDisjoint n (opar s0)
  htb : 64 ≤ tb
  htb2 : tb + impTot ≤ NR
def GBase (x : List Bool) (w n : ℕ) (s0 : St NR) (tb : ℕ) (s : St NR) : Prop :=
  (∀ q, ¬ Scr tb impTot q → s.reg q = s0.reg q) ∧ s.out = s0.out ∧ RegOK w s ∧ HeadsOK x s ∧
  OnlySrc n (opar s0) s0.cat s.cat
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {x : List Bool} {w n : ℕ}
  {s0 s : St NR} {tb : ℕ}
theorem GC.tbv (hc : GC L E R ent1 ent2 x w n s0 tb) {k : ℕ} (hk : k < 280) : (oR tb k).val = tb + k := by
  have h := hc.htb2; have hNR : NR = 512 := rfl
  exact oR_val (by simp only [impTot, impScr, rkScr, oScr] at h; omega)
theorem GC.lowN (hc : GC L E R ent1 ent2 x w n s0 tb) {q : Reg} (hq : q.val < 64) : ¬ Scr tb impTot q := by
  unfold Scr; have := hc.htb; omega
theorem GC.ownS (hc : GC L E R ent1 ent2 x w n s0 tb) {k : ℕ} (hk : k < 64) : Scr tb impTot (oR tb k) := by
  unfold Scr; rw [hc.tbv (by omega)]; simp only [impTot, impScr, rkScr, oScr]; omega
theorem GBase.low (hb : GBase x w n s0 tb s) (hc : GC L E R ent1 ent2 x w n s0 tb) {q : Reg}
    (hq : q.val < 64) : s.reg q = s0.reg q := hb.1 q (hc.lowN hq)
theorem GBase.oparEq (hb : GBase x w n s0 tb s) (hc : GC L E R ent1 ent2 x w n s0 tb) : opar s = opar s0 := by
  have e : ∀ k, k < 64 → s.reg (rg k) = s0.reg (rg k) := fun k hk =>
    hb.low hc (by rw [rg_val (by have : NR = 512 := rfl; omega)]; exact hk)
  unfold opar
  simp only [RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RMb, RMst, RWb, RWst, RWw,
    RMd, RMi, RMj]
  rw [e 16 (by norm_num), e 17 (by norm_num), e 18 (by norm_num), e 19 (by norm_num), e 20 (by norm_num),
    e 21 (by norm_num), e 22 (by norm_num), e 23 (by norm_num), e 24 (by norm_num), e 25 (by norm_num),
    e 26 (by norm_num), e 27 (by norm_num), e 28 (by norm_num), e 29 (by norm_num), e 30 (by norm_num),
    e 31 (by norm_num), e 32 (by norm_num), e 33 (by norm_num), e 34 (by norm_num), e 35 (by norm_num)]
theorem GBase.catLen (hb : GBase x w n s0 tb s) : s.cat.length = s0.cat.length :=
  (onlySrc_iff.mp hb.2.2.2.2).1
theorem GBase.std (hb : GBase x w n s0 tb s) (hc : GC L E R ent1 ent2 x w n s0 tb) : StdPre x w n s := by
  have hS := hc.hS
  obtain ⟨h1, h2, h3, _, _, h6, h7⟩ := hS
  have hl : LowSame s0 s := fun q hq _ => hb.low hc hq
  refine ⟨h1, h2, globals_of_low hl h3, hb.2.2.1, hb.2.2.2.1, ?_, ?_⟩ <;> rw [hb.catLen] <;> assumption
theorem GBase.refl (hc : GC L E R ent1 ent2 x w n s0 tb) : GBase x w n s0 tb s0 :=
  ⟨fun _ _ => rfl, rfl, hc.hS.rok, hc.hS.heads, onlySrc_refl _ _ _⟩
theorem GBase.fc (hb : GBase x w n s0 tb s) (hc : GC L E R ent1 ent2 x w n s0 tb) :
    FC E R ent1 ent2 x w n s (gF tb) (gE tb) (gYv tb) (gKk tb) (gUu tb) tb (tb + 64) := by
  have hop := hb.oparEq hc
  have htb := hc.htb
  have h2 := hc.htb2
  have hNR : NR = 512 := rfl
  simp only [impTot, impScr, rkScr, oScr] at h2
  refine ⟨hc.hE, hc.hR, hc.hO, hc.hCB, hc.hRV, hb.std hc, by rw [hop]; exact hc.hP, by rw [hop]; exact hc.hpe,
    by rw [hop]; exact hc.hzf, hc.htb, by omega, by omega, by simp only [rTot, rkScr, oScr]; omega,
    Or.inl (by omega), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> (try unfold Scr) <;>
      rw [hc.tbv (by norm_num)] <;> (try simp only [rTot, rkScr, oScr]) <;> omega
  · have hv : ∀ k, k < 280 → (oR tb k).val = tb + k := fun k hk => hc.tbv hk
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
      rw [hv _ (by norm_num), hv _ (by norm_num)] at this <;> omega
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem Terminates.heads' {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hH : HeadsOK x s) (hR : RegOK w s) :
    Terminates x w P s (fun s' => Q s' ∧ HeadsOK x s' ∧ s'.cat.length = s.cat.length ∧ RegOK w s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, Exec.heads he hH.1 hH.2, Exec.catLen he, Exec.regOK he hR⟩, ht⟩
theorem runOps_regs_cat (l : List (Op NR)) (hl : ∀ o ∈ l, ∃ r, o = .clr r ∨ o = .inc r ∨ ∃ t, o = .add r t)
    (s : St NR) : (runOps x w l s).cat = s.cat ∧ (runOps x w l s).out = s.out ∧
      (runOps x w l s).ih = s.ih ∧ (runOps x w l s).ch = s.ch := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons o l ih =>
    rw [runOps_cons]
    have h := ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) (o.sem x w s)
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    obtain ⟨r, h' | h' | ⟨t, h'⟩⟩ := hl o (by simp)
    all_goals subst h'; simp [Op.sem, setReg]
theorem two_C_lt {n C : ℕ} (h : WideOK n C w) : 2 * C + 2 < 2 ^ w := by
  have h2 := wB_pow_lt (n := n) (C := C) (k := 2) (by norm_num) h
  have h3 : C + 16 ≤ wB n C := by unfold wB; generalize 2 ^ gB n = a; omega
  have h4 : (C + 16) ^ 2 ≤ wB n C ^ 2 := Nat.pow_le_pow_left h3 2
  have h5 : 2 * C + 2 < (C + 16) ^ 2 := by nlinarith
  omega
theorem RSt_v : RSt.val = 19 := rfl
theorem RSb_v : RSb.val = 18 := rfl
theorem RSw_v : RSw.val = 20 := rfl
theorem RS_v : RS.val = 3 := rfl
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR} {tb : ℕ}
theorem GBase.step {s s' : St NR} (hb : GBase x w n s0 tb s) (h1 : ∀ q, ¬ Scr tb impTot q → s'.reg q = s.reg q)
    (h2 : s'.out = s.out) (h3 : RegOK w s') (h4 : HeadsOK x s') (h5 : OnlySrc n (opar s0) s.cat s'.cat) :
    GBase x w n s0 tb s' :=
  ⟨fun q hq => (h1 q hq).trans (hb.1 q hq), h2.trans hb.2.1, h3, h4, onlySrc_trans hb.2.2.2.2 h5⟩
theorem GC.libN (hc : GC L E R ent1 ent2 x w n s0 tb) {q : Reg} (hq : q.val < tb + 56) : ¬ Scr (tb + 56) libScr q := by
  unfold Scr; omega
theorem GC.libS (hc : GC L E R ent1 ent2 x w n s0 tb) {q : Reg} (hq : Scr (tb + 56) libScr q) : Scr tb impTot q := by
  unfold Scr at *; simp only [impTot, impScr, rkScr, oScr, libScr] at *; omega
theorem GC.lib2 (hc : GC L E R ent1 ent2 x w n s0 tb) : tb + 56 + libScr ≤ NR := by
  have := hc.htb2; simp only [impTot, impScr, rkScr, oScr, libScr] at *; omega
theorem GC.fieldLen (hc : GC L E R ent1 ent2 x w n s0 tb) {e : ℕ} (he : e < gS n) :
    fAddr (opar s0) e + (opar s0).sw ≤ s0.cat.length := by
  have h1 := hc.hP.2.2.2.2.2.2.2.1 e he
  have h2 := hc.hS.2.2.2.2.2.1
  unfold gU at h2; unfold fAddr; omega
theorem GC.fieldW (hc : GC L E R ent1 ent2 x w n s0 tb) {e : ℕ} (he : e < gS n) :
    2 * (e * (opar s0).st) < 2 ^ w ∧ fAddr (opar s0) e < 2 ^ w := by
  have h1 := hc.fieldLen he
  have h2 := two_C_lt hc.hS.2.2.2.2.2.2
  unfold fAddr at h1 ⊢; constructor <;> omega
theorem GC.one_lt (hc : GC L E R ent1 ent2 x w n s0 tb) : 1 < 2 ^ (opar s0).sw := by
  have : 1 ≤ gLg n := by unfold gLg; omega
  exact Nat.one_lt_two_pow (by have := hc.hsw; omega)
theorem GC.w1 (hc : GC L E R ent1 ent2 x w n s0 tb) : 1 ≤ w := w_pos_of_wide hc.hS.2.2.2.2.2.2
def GIn (x : List Bool) (w n : ℕ) (s0 : St NR) (tb k : ℕ) (s : St NR) : Prop :=
  GBase x w n s0 tb s ∧ ∀ e, e < k → bitsVal s.cat (fAddr (opar s0) e) (opar s0).sw = 1
def gIB (w C : ℕ) : ℕ := 20 * (w + 2) + (3 + 10 * (2 * C + w + 2))
theorem initStep (hc : GC L E R ent1 ent2 x w n s0 tb) :
    ∀ k s, k < gS n → GIn x w n s0 tb k s → s.reg (gC tb) = k → s.reg RS = gS n →
      Terminates x w (gInitBody L tb) s
        (fun s' => GIn x w n s0 tb (k + 1) s' ∧ s'.reg (gC tb) = k ∧ s'.reg RS = gS n)
        (gIB w s0.cat.length) := by
  intro k s hk hI hku hRS
  obtain ⟨hb, hfld⟩ := hI
  have hv : ∀ j, j < 280 → (oR tb j).val = tb + j := fun j hj => hc.tbv hj
  have htb := hc.htb
  have hop := hb.oparEq hc
  have hst : s.reg RSt = (opar s0).st := by rw [← hop]; rfl
  have hsb : s.reg RSb = (opar s0).sb := by rw [← hop]; rfl
  have hswr : s.reg RSw = (opar s0).sw := by rw [← hop]; rfl
  have hL := hc.hL
  have hlen := hb.catLen
  obtain ⟨hW1, hW2⟩ := hc.fieldW hk
  have hw1 := hc.w1
  unfold gInitBody
  refine (Terminates.heads' (hL.mul x w (gA tb) (gC tb) RSt (tb + 56) s hc.lib2
    (hc.libN (by rw [hv 38 (by norm_num)]; omega)) (hc.libN (by rw [hv 37 (by norm_num)]; omega))
    (hc.libN (by rw [RSt_v]; omega)) hb.2.2.1 (by rw [hku, hst]; exact hW1)) hb.2.2.2.1 hb.2.2.1).seq
    (fun s1 h1 => ?_)
  obtain ⟨⟨h1a, ⟨h1fr, h1cat, h1out⟩, _⟩, h1H, _, h1R⟩ := h1
  rw [hku, hst] at h1a
  have e1 : ∀ q : Reg, q ≠ gA tb → ¬ Scr (tb + 56) libScr q → s1.reg q = s.reg q := fun q h h' =>
    h1fr q (fun h'' => h''.elim h h')
  have nTA : gT tb ≠ gA tb := fun h => by have := congrArg Fin.val h; rw [hv 39 (by norm_num), hv 38 (by norm_num)] at this; omega
  have nBA : RSb ≠ gA tb := fun h => by have := congrArg Fin.val h; rw [hv 38 (by norm_num)] at this; rw [RSb_v] at this; omega
  have hsb1 : s1.reg RSb = (opar s0).sb := by
    rw [e1 _ nBA (hc.libN (by rw [RSb_v]; omega)), hsb]
  refine (Terminates.ops' [.add (gA tb) RSb, .clr (gT tb), .inc (gT tb)] s1 (fun s2 => s2 = runOps x w
    [.add (gA tb) RSb, .clr (gT tb), .inc (gT tb)] s1) rfl).seq (fun s2 h2 => ?_)
  have hops := runOps_regs_cat (x := x) (w := w) [.add (gA tb) RSb, .clr (gT tb), .inc (gT tb)] (by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨_, Or.inr (Or.inr ⟨_, rfl⟩)⟩
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl)⟩) s1
  rw [← h2] at hops
  have h2A : s2.reg (gA tb) = fAddr (opar s0) k := by
    rw [h2]; simp [runOps, Op.sem, setReg_reg, nTA, Ne.symm nTA, nBA, h1a, hsb1]
    unfold fAddr; rw [Nat.mod_eq_of_lt (by unfold fAddr at hW2; omega)]; ring
  have h2T : s2.reg (gT tb) = 1 := by
    rw [h2]; simp [runOps, Op.sem, setReg_reg, one_mod_pow hw1]
  have e2 : ∀ q : Reg, q ≠ gA tb → q ≠ gT tb → s2.reg q = s1.reg q := by
    intro q h h'; rw [h2]; simp [runOps, Op.sem, setReg_reg, h, h']
  have h2R : RegOK w s2 := by
    rw [h2]; simp only [runOps, List.foldl_cons, List.foldl_nil]
    exact ((h1R.sem _).sem _).sem _
  have h2H : HeadsOK x s2 := by
    exact ⟨by rw [hops.2.2.1]; exact h1H.1, by rw [hops.2.2.2, hops.1]; exact h1H.2⟩
  have h2sw : s2.reg RSw = (opar s0).sw := by
    rw [e2 _ (fun h => by have := congrArg Fin.val h; rw [hv 38 (by norm_num)] at this; rw [RSw_v] at this; omega)
      (fun h => by have := congrArg Fin.val h; rw [hv 39 (by norm_num)] at this; rw [RSw_v] at this; omega),
      e1 _ (fun h => by have := congrArg Fin.val h; rw [hv 38 (by norm_num)] at this; rw [RSw_v] at this; omega)
      (hc.libN (by rw [RSw_v]; omega)), hswr]
  have hcat2 : s2.cat = s.cat := by rw [hops.1, h1cat]
  have hfl := hc.fieldLen hk
  have hsw_w : (opar s0).sw < w := hc.hP.2.2.1
  refine (Terminates.heads' (hL.writeBits x w (gA tb) RSw (gT tb) (tb + 56) s2 hc.lib2
    (hc.libN (by rw [hv 38 (by norm_num)]; omega)) (hc.libN (by rw [RSw_v]; omega))
    (hc.libN (by rw [hv 39 (by norm_num)]; omega)) h2R (by rw [h2sw]; exact hsw_w) h2H.2
    (by rw [h2A, h2sw, hcat2, hlen]; exact hfl)) h2H h2R).mono ?_ ?_
  · rintro s3 ⟨⟨h3cat, h3fr, h3out, _, _⟩, h3H, _, h3R⟩
    rw [h2A, h2sw, h2T, hcat2] at h3cat
    have g : ∀ q : Reg, q ≠ gA tb → q ≠ gT tb → ¬ Scr (tb + 56) libScr q → s3.reg q = s.reg q := by
      intro q a b c; rw [h3fr q c, e2 q a b, e1 q a c]
    have nC : ∀ q : Reg, q.val < 64 → q ≠ gA tb ∧ q ≠ gT tb := by
      intro q hq; constructor <;> intro h <;> rw [h] at hq <;> rw [hv _ (by norm_num)] at hq <;> omega
    refine ⟨⟨hb.step (fun q hq => ?_) (by rw [h3out, hops.2.1, h1out]) h3R h3H
      (by rw [h3cat]; exact onlySrc_write _ _ hk 1), fun e he => ?_⟩, ?_, ?_⟩
    · apply g
      · intro h; rw [h] at hq; exact hq (hc.ownS (by norm_num))
      · intro h; rw [h] at hq; exact hq (hc.ownS (by norm_num))
      · intro h; exact hq (hc.libS h)
    · rw [h3cat, field_write _ hc.hSD.1 _ _ _ (by rw [hlen]; exact hfl) hc.one_lt]
      split_ifs with hek
      · rfl
      · exact hfld e (by omega)
    · rw [g _ (fun h => by have := congrArg Fin.val h; rw [hv 37 (by norm_num), hv 38 (by norm_num)] at this; omega)
        (fun h => by have := congrArg Fin.val h; rw [hv 37 (by norm_num), hv 39 (by norm_num)] at this; omega)
        (hc.libN (by rw [hv 37 (by norm_num)]; omega)), hku]
    · rw [g _ (nC RS (by rw [RS_v]; norm_num)).1 (nC RS (by rw [RS_v]; norm_num)).2
        (hc.libN (by rw [RS_v]; omega)), hRS]
  · rw [h2A, h2sw]
    (try unfold gIB)
    have : s2.ch ≤ s0.cat.length := by rw [← hlen, ← hcat2]; exact h2H.2
    have : fAddr (opar s0) k ≤ s0.cat.length := by omega
    (try simp only [List.length_cons, List.length_nil])
    omega
theorem regOK_setReg {s : St NR} (h : RegOK w s) (r : Reg) {v : ℕ} (hv : v < 2 ^ w) :
    RegOK w (setReg s r v) := by
  intro q
  by_cases hq : q = r
  · subst hq; rw [setReg_reg_self]; exact hv
  · rw [setReg_reg_ne _ _ hq]; exact h q
theorem GC.gS_lt (hc : GC L E R ent1 ent2 x w n s0 tb) : gS n < 2 ^ w := by
  have h := hc.hS.2.2.1.2.2.1
  rw [← h]; exact hc.hS.2.2.2.1 _
theorem GC.gCs (hc : GC L E R ent1 ent2 x w n s0 tb) : gC tb ≠ RS := by
  intro h; have := congrArg Fin.val h; rw [hc.tbv (by norm_num), RS_v] at this; omega
theorem GIn.setC (hc : GC L E R ent1 ent2 x w n s0 tb) {k : ℕ} {s : St NR} (h : GIn x w n s0 tb k s)
    {v : ℕ} (hv : v < 2 ^ w) : GIn x w n s0 tb k (setReg s (gC tb) v) := by
  obtain ⟨hb, hf⟩ := h
  refine ⟨⟨fun q hq => ?_, hb.2.1, regOK_setReg hb.2.2.1 _ hv, hb.2.2.2.1, hb.2.2.2.2⟩, hf⟩
  have hne : q ≠ gC tb := fun h' => hq (by rw [h']; exact hc.ownS (by norm_num))
  rw [setReg_reg_ne _ _ hne]; exact hb.1 q hq
theorem initLoop (hc : GC L E R ent1 ent2 x w n s0 tb) (s : St NR) (hI : GIn x w n s0 tb 0 s)
    (h0 : s.reg (gC tb) = 0) (hRS : s.reg RS = gS n) :
    Terminates x w (forUp (gC tb) RS (gInitBody L tb)) s
      (fun s' => GIn x w n s0 tb (gS n) s' ∧ s'.reg (gC tb) = gS n ∧ s'.reg RS = gS n)
      ((gS n - 0 + 1) * (gIB w s0.cat.length + 2)) :=
  Terminates.forUp2 (GIn x w n s0 tb) (gS n) (gIB w s0.cat.length) hc.gS_lt hc.gCs
    (fun k s hk hI _ => hI.setC hc (by have := hc.gS_lt; omega)) (initStep hc) 0 s (Nat.zero_le _) hI h0 hRS
theorem initPhase (hc : GC L E R ent1 ent2 x w n s0 tb) :
    Terminates x w (.seq (ops [.clr (gC tb)]) (forUp (gC tb) RS (gInitBody L tb))) s0
      (fun s' => GIn x w n s0 tb (gS n) s') (1 + (gS n + 1) * (gIB w s0.cat.length + 2)) := by
  have hRS : s0.reg RS = gS n := hc.hS.2.2.1.2.2.1
  refine (Terminates.ops' [.clr (gC tb)] s0 (fun s => s = setReg s0 (gC tb) 0) rfl).seq
    (fun s h => ?_) |>.mono (fun _ h => h) le_rfl
  subst h
  have hI0 : GIn x w n s0 tb 0 s0 := ⟨GBase.refl hc, fun e he => absurd he (Nat.not_lt_zero _)⟩
  refine (initLoop hc _ (GIn.setC hc hI0
    (Nat.two_pow_pos _)) (setReg_reg_self _ _ _) (by rw [setReg_reg_ne _ _ hc.gCs.symm, hRS])).mono
    (fun _ h => h.1) (by simp)
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR} {tb : ℕ}
def gFB (x : List Bool) (w n : ℕ) (s0 : St NR) : ℕ :=
  findCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w)
theorem findG (hc : GC L E R ent1 ent2 x w n s0 tb) {s : St NR} (hb : GBase x w n s0 tb s) :
    Terminates x w (gFind R ent1 tb) s
      (fun s' => ImpOut x s.cat n (opar s0) (s'.reg (gF tb)) (s'.reg (gE tb)) (s'.reg (gYv tb))
          (s'.reg (gKk tb)) (s'.reg (gUu tb)) ∧ GBase x w n s0 tb s' ∧ s'.cat = s.cat)
      (gFB x w n s0) := by
  have hop := hb.oparEq hc
  have hlen := hb.catLen
  unfold gFind
  refine (findImpI_spec (hb.fc hc)).mono ?_ ?_
  · rintro s' ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hop] at h1
    refine ⟨h1, ⟨fun q hq => ?_, h4.trans hb.2.1, h5, h6, by rw [h3]; exact hb.2.2.2.2⟩, h3⟩
    rw [h2 q ?_ ?_ ?_]
    · exact hb.1 q hq
    · intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hq (hc.ownS (by norm_num))
    · intro h; apply hq; unfold Scr at *; simp only [impTot, impScr, rkScr, oScr]; omega
    · intro h; apply hq; unfold Scr at *; simp only [impTot, impScr, rkScr, oScr, rTot] at *; omega
  · unfold gFB RCost; rw [hop, hlen]
theorem writeStep (hc : GC L E R ent1 ent2 x w n s0 tb) {s : St NR} (hb : GBase x w n s0 tb s)
    (he : s.reg (gE tb) < gS n) (hy : s.reg (gYv tb) < 2 ^ (opar s0).sw) :
    Terminates x w (gWrite L tb) s
      (fun s' => GBase x w n s0 tb s' ∧
        s'.cat = bitsSet s.cat (fAddr (opar s0) (s.reg (gE tb))) (opar s0).sw (s.reg (gYv tb)))
      (gIB w s0.cat.length) := by
  have hv : ∀ j, j < 280 → (oR tb j).val = tb + j := fun j hj => hc.tbv hj
  have htb := hc.htb
  have hop := hb.oparEq hc
  have hst : s.reg RSt = (opar s0).st := by rw [← hop]; rfl
  have hsb : s.reg RSb = (opar s0).sb := by rw [← hop]; rfl
  have hswr : s.reg RSw = (opar s0).sw := by rw [← hop]; rfl
  have hL := hc.hL
  have hlen := hb.catLen
  obtain ⟨hW1, hW2⟩ := hc.fieldW he
  have hfl := hc.fieldLen he
  have hsw_w : (opar s0).sw < w := hc.hP.2.2.1
  set e := s.reg (gE tb) with he_def
  set y := s.reg (gYv tb) with hy_def
  have key : Terminates x w (gWrite L tb) s
      (fun s' => GBase x w n s0 tb s' ∧ s'.cat = bitsSet s.cat (fAddr (opar s0) e) (opar s0).sw y)
      (20 * (w + 2) + (1 + 10 * (s0.cat.length + s0.cat.length + (opar s0).sw + 2))) := by
    unfold gWrite
    refine (Terminates.heads' (hL.mul x w (gA tb) (gE tb) RSt (tb + 56) s hc.lib2
      (hc.libN (by rw [hv 38 (by norm_num)]; omega)) (hc.libN (by rw [hv 33 (by norm_num)]; omega))
      (hc.libN (by rw [RSt_v]; omega)) hb.2.2.1 (by rw [← he_def, hst]; exact hW1)) hb.2.2.2.1 hb.2.2.1).seq
      (fun s1 h1 => ?_)
    obtain ⟨⟨h1a, ⟨h1fr, h1cat, h1out⟩, _⟩, h1H, _, h1R⟩ := h1
    rw [← he_def, hst] at h1a
    have e1 : ∀ q : Reg, q ≠ gA tb → ¬ Scr (tb + 56) libScr q → s1.reg q = s.reg q := fun q h h' =>
      h1fr q (fun h'' => h''.elim h h')
    have nBA : RSb ≠ gA tb := fun h => by
      have := congrArg Fin.val h; rw [hv 38 (by norm_num)] at this; rw [RSb_v] at this; omega
    have hsb1 : s1.reg RSb = (opar s0).sb := by
      rw [e1 _ nBA (hc.libN (by rw [RSb_v]; omega)), hsb]
    refine (Terminates.ops' [.add (gA tb) RSb] s1 (fun s2 => s2 = runOps x w [.add (gA tb) RSb] s1) rfl).seq
      (fun s2 h2 => ?_)
    have hops := runOps_regs_cat (x := x) (w := w) [.add (gA tb) RSb] (by
      intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ⟨_, Or.inr (Or.inr ⟨_, rfl⟩)⟩) s1
    rw [← h2] at hops
    have h2A : s2.reg (gA tb) = fAddr (opar s0) e := by
      rw [h2]; simp [runOps, Op.sem, setReg_reg, nBA, h1a, hsb1]
      unfold fAddr; rw [Nat.mod_eq_of_lt (by unfold fAddr at hW2; omega)]; ring
    have e2 : ∀ q : Reg, q ≠ gA tb → s2.reg q = s1.reg q := by
      intro q h; rw [h2]; simp [runOps, Op.sem, setReg_reg, h]
    have h2R : RegOK w s2 := by
      rw [h2]; simp only [runOps, List.foldl_cons, List.foldl_nil]
      exact h1R.sem _
    have h2H : HeadsOK x s2 := by
      exact ⟨by rw [hops.2.2.1]; exact h1H.1, by rw [hops.2.2.2, hops.1]; exact h1H.2⟩
    have nA : ∀ q : Reg, q.val < 64 → q ≠ gA tb := by
      intro q hq h; rw [h] at hq; rw [hv _ (by norm_num)] at hq; omega
    have h2sw : s2.reg RSw = (opar s0).sw := by
      rw [e2 _ (nA _ (by rw [RSw_v]; norm_num)), e1 _ (nA _ (by rw [RSw_v]; norm_num))
        (hc.libN (by rw [RSw_v]; omega)), hswr]
    have nYA : gYv tb ≠ gA tb := fun h => by
      have := congrArg Fin.val h; rw [hv 34 (by norm_num), hv 38 (by norm_num)] at this; omega
    have h2y : s2.reg (gYv tb) = y := by
      rw [e2 _ nYA, e1 _ nYA (hc.libN (by rw [hv 34 (by norm_num)]; omega))]
    have hcat2 : s2.cat = s.cat := by rw [hops.1, h1cat]
    refine (Terminates.heads' (hL.writeBits x w (gA tb) RSw (gYv tb) (tb + 56) s2 hc.lib2
      (hc.libN (by rw [hv 38 (by norm_num)]; omega)) (hc.libN (by rw [RSw_v]; omega))
      (hc.libN (by rw [hv 34 (by norm_num)]; omega)) h2R (by rw [h2sw]; exact hsw_w) h2H.2
      (by rw [h2A, h2sw, hcat2, hlen]; exact hfl)) h2H h2R).mono ?_ ?_
    · rintro s3 ⟨⟨h3cat, h3fr, h3out, _, _⟩, h3H, _, h3R⟩
      rw [h2A, h2sw, h2y, hcat2] at h3cat
      refine ⟨hb.step (fun q hq => ?_) (by rw [h3out, hops.2.1, h1out]) h3R h3H
        (by rw [h3cat]; exact onlySrc_write _ _ he y), h3cat⟩
      have hqA : q ≠ gA tb := by intro h; rw [h] at hq; exact hq (hc.ownS (by norm_num))
      have hqL : ¬ Scr (tb + 56) libScr q := fun h => hq (hc.libS h)
      rw [h3fr q hqL, e2 q hqA, e1 q hqA hqL]
    · rw [h2A, h2sw]
      have : s2.ch ≤ s0.cat.length := by rw [← hlen, ← hcat2]; exact h2H.2
      have : fAddr (opar s0) e ≤ s0.cat.length := by omega
      omega
  exact key.mono (fun _ h => h) (by unfold gIB; omega)
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def FOK (n : ℕ) (P : OPar) (c : List Bool) : Prop :=
  ∀ e, e < gS n → 1 ≤ bitsVal c (fAddr P e) P.sw ∧ bitsVal c (fAddr P e) P.sw ≤ gY n
def GLs (x : List Bool) (w n : ℕ) (s0 : St NR) (tb : ℕ) (s : St NR) : Prop :=
  GBase x w n s0 tb s ∧ FOK n (opar s0) s.cat ∧
  ImpOut x s.cat n (opar s0) (s.reg (gF tb)) (s.reg (gE tb)) (s.reg (gYv tb)) (s.reg (gKk tb)) (s.reg (gUu tb))
noncomputable def gPhi (x : List Bool) (n : ℕ) (P : OPar) (c : List Bool) : ℕ :=
  (P.N + 1) * (M1 x c n P).rank + (defi (M1 x c n P)).card
def gK0 (P : OPar) : ℕ := (P.N + 1) * P.N + P.N
noncomputable def gMu (x : List Bool) (n : ℕ) (P : OPar) (c : List Bool) : ℕ := gK0 P - gPhi x n P c
theorem gPhi_le (x : List Bool) (n : ℕ) (P : OPar) (c : List Bool) : gPhi x n P c ≤ gK0 P := by
  unfold gPhi gK0
  have h1 : (M1 x c n P).rank ≤ P.N := by
    have := Matrix.rank_le_card_width (M1 x c n P); simpa using this
  have h2 : (defi (M1 x c n P)).card ≤ P.N := by
    have := Finset.card_le_univ (defi (M1 x c n P)); simpa using this
  have := Nat.mul_le_mul_left (P.N + 1) h1
  omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR} {tb : ℕ}
theorem GC.NleN2 (hc : GC L E R ent1 ent2 x w n s0 tb) : (opar s0).N ≤ gN2 n := by
  have := hc.hP.N_le; unfold gN2; omega
theorem GC.gY_lt (hc : GC L E R ent1 ent2 x w n s0 tb) : gY n < 2 ^ (opar s0).sw := by
  have h1 := N2_lt_lg n
  have h2 : 2 ^ gLg n ≤ 2 ^ (opar s0).sw := Nat.pow_le_pow_right (by norm_num) hc.hsw
  unfold gY gN2; omega
theorem GC.vpos_lt (hc : GC L E R ent1 ent2 x w n s0 tb) {c : List Bool} {e : ℕ}
    (h : ValidPos x c n (opar s0) e) : e < gS n := by
  obtain ⟨i, j, hij, hjN, rfl, _⟩ := h
  have hN := hc.NleN2
  unfold gS
  calc i * gN2 n + j < (i + 1) * gN2 n := by rw [Nat.succ_mul]; omega
    _ ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
theorem loopStep (hc : GC L E R ent1 ent2 x w n s0 tb) (hPot : ImprovesPotential) :
    ∀ s, GLs x w n s0 tb s → (Cond.neg (.zero (gF tb))).eval x s = true →
      Terminates x w (.seq (gWrite L tb) (gFind R ent1 tb)) s
        (fun s' => GLs x w n s0 tb s' ∧ gMu x n (opar s0) s'.cat < gMu x n (opar s0) s.cat)
        (gIB w s0.cat.length + gFB x w n s0) := by
  rintro s ⟨hb, hf, hio⟩ hcnd
  have hF : s.reg (gF tb) ≠ 0 := by simpa [Cond.eval] using hcnd
  rcases hio with ⟨h0, _⟩ | ⟨_, hvp, hy1, hy2, himp, _⟩
  · exact absurd h0 hF
  have he := hc.vpos_lt hvp
  have hyl : s.reg (gYv tb) < 2 ^ (opar s0).sw := lt_of_le_of_lt hy2 hc.gY_lt
  refine (writeStep hc hb he hyl).seq (fun s1 h1 => ?_)
  obtain ⟨hb1, hcat1⟩ := h1
  refine (findG hc hb1).mono ?_ le_rfl
  rintro s2 ⟨hio2, hb2, hcat2⟩
  have hlenc : fAddr (opar s0) (s.reg (gE tb)) + (opar s0).sw ≤ s.cat.length := by
    rw [hb.catLen]; exact hc.fieldLen he
  have hM : M1 x s1.cat n (opar s0) = M1 x s.cat n ((opar s0).pert (s.reg (gE tb)) (s.reg (gYv tb))) := by
    rw [hcat1]; exact M1_write _ hc.hpe hc.hsp hc.hSD hc.NleN2 s.cat he hlenc hyl
  refine ⟨⟨hb2, ?_, by rw [hcat2]; exact hio2⟩, ?_⟩
  · rw [hcat2, hcat1]; intro e' he'
    rw [field_write _ hc.hSD.1 _ _ _ hlenc hyl]
    split_ifs
    · exact ⟨hy1, hy2⟩
    · exact hf e' he'
  · have hlt : gPhi x n (opar s0) s.cat < gPhi x n (opar s0) s1.cat := by
      unfold gPhi; rw [hM]; exact hPot _ _ himp
    unfold gMu; rw [hcat2]
    exact Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (gPhi_le _ _ _ _)) hlt
theorem mainLoop (hc : GC L E R ent1 ent2 x w n s0 tb) (hPot : ImprovesPotential) (s : St NR)
    (hI : GLs x w n s0 tb s) :
    Terminates x w (.loop (.neg (.zero (gF tb))) (.seq (gWrite L tb) (gFind R ent1 tb))) s
      (fun s' => GBase x w n s0 tb s' ∧ FOK n (opar s0) s'.cat ∧ NoImp x s'.cat n (opar s0))
      ((gK0 (opar s0) + 1) * (gIB w s0.cat.length + gFB x w n s0 + 1)) := by
  refine (Terminates.loop (GLs x w n s0 tb) (fun s => gMu x n (opar s0) s.cat) _ (loopStep hc hPot) s hI).mono
    ?_ ?_
  · rintro s' ⟨⟨hb, hf, hio⟩, hc'⟩
    have hF : s'.reg (gF tb) = 0 := by simpa [Cond.eval] using hc'
    rcases hio with ⟨_, hno⟩ | ⟨h1, _⟩
    · exact ⟨hb, hf, hno⟩
    · rw [hF] at h1; exact absurd h1 (by norm_num)
  · exact Nat.mul_le_mul_right _ (by unfold gMu; omega)
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem kG_congr {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) {k k' : ℕ → ℕ → Bool}
    (h : ∀ i j, i < m + d → j < m + d → k i j = k' i j) : kG G d k = kG G d k' := by
  ext p q
  exact and_congr_right (fun _ => by
    rw [h _ _ (lt_of_le_of_lt (min_le_left _ _) p.isLt) (max_lt p.isLt q.isLt)])
theorem pairS_lt {n i j : ℕ} (hi : i < gN2 n) (hj : j < gN2 n) : i * gN2 n + j < gS n := by
  unfold gS
  calc i * gN2 n + j < (i + 1) * gN2 n := by rw [Nat.succ_mul]; omega
    _ ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR} {tb : ℕ}
theorem gls_cost_le (hc : GC L E R ent1 ent2 x w n s0 tb) :
    1 + ((gS n - 0 + 1) * (gIB w s0.cat.length + 2) + (gFB x w n s0 +
      ((gK0 (opar s0) + 1) * (gIB w s0.cat.length + gFB x w n s0 + 1) + RCost x w n s0))) ≤
      pc n x.length s0.cat.length w 32 := by
  have hF : gFB x w n s0 ≤ pc n x.length s0.cat.length w 26 := by
    unfold gFB RCost; exact findCost_pc hc.hP.N_le
  have hR : RCost x w n s0 ≤ gFB x w n s0 := by unfold gFB findCost; omega
  have hN := hc.hP.N_le
  have h8 := pow8_le_B n
  have hgb : 24 ≤ gB n := by have := gLg_ge n; unfold gB; omega
  have h24 : 2 ^ 24 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) hgb
  have hsq : (2 * n + 2) ^ 2 ≤ (2 * n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hS1 : gS n + 1 ≤ (2 * n + 2) ^ 2 := by unfold gS gN2; nlinarith
  have hK1 : gK0 (opar s0) + 1 ≤ (2 * n + 2) ^ 2 := by
    unfold gK0
    have : ((opar s0).N + 1) * (opar s0).N ≤ (2 * n + 1) * (2 * n) := Nat.mul_le_mul (by omega) hN
    nlinarith
  unfold pc at hF ⊢
  set B := 2 ^ gB n + x.length + s0.cat.length + gK n + w + 16 with hBdef
  have hpB : 2 ^ gB n ≤ B := by rw [hBdef]; omega
  have hB : 64 ≤ B := by omega
  have hBB : 64 * B ≤ B * B := Nat.mul_le_mul_right _ hB
  have p2 : B * B ≤ B ^ 26 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have p27 : B ^ 27 = B * B ^ 26 := pow_succ' B 26
  have p28 : 64 * B ^ 27 ≤ B ^ 28 := pw_step hB 27
  have p32 : B ^ 28 ≤ B ^ 32 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hI : gIB w s0.cat.length + 2 ≤ B * B := by
    unfold gIB
    have : w + s0.cat.length ≤ B := by rw [hBdef]; omega
    omega
  have m1 : (gS n - 0 + 1) * (gIB w s0.cat.length + 2) ≤ B * B ^ 26 :=
    Nat.mul_le_mul (by omega) (by omega)
  have m2 : (gK0 (opar s0) + 1) * (gIB w s0.cat.length + gFB x w n s0 + 1) ≤ B * (3 * B ^ 26) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : B * (3 * B ^ 26) = 3 * (B * B ^ 26) := Nat.mul_left_comm _ _ _
  have : B ^ 26 ≤ B * B ^ 26 := Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem glsSpec (hc : GC L E R ent1 ent2 x w n s0 tb) (hPot : ImprovesPotential) (hB : Bridge1)
    (hGL : GeelenLocalOpt) (G : SimpleGraph (Fin n)) (hx : x = graphBits G) (out : Reg)
    (hout : 64 ≤ out.val) (hout2 : ¬ Scr tb impTot out) :
    Terminates x w (glsP L R ent1 out tb) s0
      (fun s' => OnlySrc n (opar s0) s0.cat s'.cat ∧
        (∀ i j, i < (opar s0).N → j < (opar s0).N →
          1 ≤ aV s'.cat (gN2 n) (opar s0) i j ∧ aV s'.cat (gN2 n) (opar s0) i j ≤ gY n) ∧
        NoImp x s'.cat n (opar s0) ∧
        s'.reg out = 2 * matchingNumber (kG G (opar s0).d (keepM s0.cat (gN2 n) (opar s0))) ∧
        (M1 x s'.cat n (opar s0)).rank = 2 * matchingNumber (kG G (opar s0).d (keepM s0.cat (gN2 n) (opar s0))) ∧
        (∀ q, q ≠ out → ¬ Scr tb impTot q → s'.reg q = s0.reg q) ∧
        s'.out = s0.out ∧ RegOK w s' ∧ HeadsOK x s')
      (pc n x.length s0.cat.length w 32) := by
  have hRS : s0.reg RS = gS n := hc.hS.2.2.1.2.2.1
  have htb := hc.htb
  have htb2 := hc.htb2
  simp only [impTot, impScr, rkScr, oScr] at htb2
  have hP := hc.hP
  refine (Terminates.seq (B₂ := (gS n - 0 + 1) * (gIB w s0.cat.length + 2) + (gFB x w n s0 +
      ((gK0 (opar s0) + 1) * (gIB w s0.cat.length + gFB x w n s0 + 1) + RCost x w n s0)))
    (Terminates.ops' [.clr (gC tb)] s0 (fun s => s = setReg s0 (gC tb) 0) rfl) (fun s1 h1 => ?_)).mono
    (fun _ h => h) (gls_cost_le hc)
  subst h1
  have hI0 : GIn x w n s0 tb 0 s0 := ⟨GBase.refl hc, fun e he => absurd he (Nat.not_lt_zero _)⟩
  refine Terminates.seq (initLoop hc _ (GIn.setC hc hI0 (Nat.two_pow_pos _)) (setReg_reg_self _ _ _)
    (by rw [setReg_reg_ne _ _ hc.gCs.symm, hRS])) (fun s2 h2 => ?_)
  obtain ⟨⟨hb2, hf2⟩, _, _⟩ := h2
  refine Terminates.seq (findG hc hb2) (fun s3 h3 => ?_)
  obtain ⟨hio3, hb3, hcat3⟩ := h3
  have hY1 : 1 ≤ gY n := by unfold gY; omega
  have hGL3 : GLs x w n s0 tb s3 := by
    refine ⟨hb3, fun e he => ?_, by rw [hcat3]; exact hio3⟩
    rw [hcat3, hf2 e he]; exact ⟨le_rfl, hY1⟩
  refine Terminates.seq (mainLoop hc hPot s3 hGL3) (fun s4 h4 => ?_)
  obtain ⟨hb4, hf4, hno4⟩ := h4
  have hop4 := hb4.oparEq hc
  have hlen4 := hb4.catLen
  have hT := rank1 hc.hE hc.hR hc.hO hc.hCB hc.hRV (hb4.std hc) (by rw [hop4]; exact hP)
    (out := out) (tb := tb + 64) (by omega) (by simp only [rkScr, oScr]; omega) hout
    (by intro h; apply hout2; unfold Scr at *; simp only [impTot, impScr, rkScr, oScr] at *; omega)
  refine hT.mono ?_ (le_of_eq (by unfold RCost; rw [hop4, hlen4]))
  rintro s5 ⟨h5v, h5fr, h5cat, h5out, h5R, h5H⟩
  rw [hop4] at h5v
  have hNd : (opar s0).N = n + (opar s0).d := hP.1
  have hrank := gls_rank hB hGL G x s4.cat (opar s0) hx hNd hP.2.1 hc.hpe hc.hzf hno4
  have hkeep : kG G (opar s0).d (keepM s4.cat (gN2 n) (opar s0)) =
      kG G (opar s0).d (keepM s0.cat (gN2 n) (opar s0)) := by
    apply kG_congr
    intro i j hi hj
    have hN2 := hc.NleN2
    exact keepM_onlySrc hc.hSD hb4.2.2.2.2 i j (pairS_lt (by omega) (by omega))
  rw [hkeep] at hrank
  rw [h5cat]
  refine ⟨hb4.2.2.2.2, fun i j hi hj => ?_, hno4, h5v.trans hrank, hrank, fun q hq hq2 => ?_, h5out.trans hb4.2.1,
    h5R, h5H⟩
  · have hN2 := hc.NleN2
    rw [aV_val hc.hpe hc.hsp]
    exact hf4 _ (pairS_lt (by omega) (by omega))
  · rw [h5fr q hq (fun h => hq2 (by unfold Scr at *; simp only [impTot, impScr, rkScr, oScr] at *; omega))]
    exact hb4.1 q hq2
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def mkImp (L : LibOps) (_E : EngOps) (R : RankOps) (ent1 : EntCode) : ImpOps where
  findImp := fun rf re ry rk ru tb => findImpI R ent1 rf re ry rk ru tb (tb + 64)
  gls := fun out tb => glsP L R ent1 out tb
theorem mkImp_ok (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode)
    (hL : LibOK L) (hE : EngOK E) (hR : RankOK E R) (hO : OracleOK ent1 ent2) (hB : Bridge1)
    (hGL : GeelenLocalOpt) (hPot : ImprovesPotential) (_hLe : RankLeTwoNu)
    (hCB : CharpolyRevBound) (hRV : RankViaCharpolyRev) :
    ImpOK E (mkImp L E R ent1) := by
  refine ⟨?_, ?_⟩
  · intro x w n rf re ry rk ru tb s hS hP hpe hzf htb htb2 hnd hout
    have h2 := htb2
    simp only [impTot, impScr, rkScr, oScr] at h2
    have hc : FC E R ent1 ent2 x w n s rf re ry rk ru tb (tb + 64) := by
      refine ⟨hE, hR, hO, hCB, hRV, hS, hP, hpe, hzf, htb, by omega, by omega,
        by simp only [rTot, rkScr, oScr]; omega, Or.inl (by omega), fun q hq => ?_, hnd⟩
      obtain ⟨h1, h3⟩ := hout q hq
      refine ⟨h1, fun h => h3 ?_, fun h => h3 ?_⟩ <;> unfold Scr at * <;>
        simp only [impTot, impScr, rkScr, oScr, rTot] at * <;> omega
    refine (findImpI_spec hc).mono ?_ ?_
    · rintro s' ⟨h1, hfr, h3, h4, h5, h6⟩
      refine ⟨h1, fun q hq hq2 => hfr q hq (fun h => hq2 ?_) (fun h => hq2 ?_), h3, h4, h5, h6⟩ <;>
        unfold Scr at * <;> simp only [impTot, impScr, rkScr, oScr, rTot] at * <;> omega
    · unfold RCost; exact findCost_pc hP.N_le
  · intro x w n G out tb s hx hS hP hpe hzf hsp hsw hSD htb htb2 hout hout2
    have hc : GC L E R ent1 ent2 x w n s tb :=
      ⟨hL, hE, hR, hO, hCB, hRV, hS, hP, hpe, hzf, hsp, hsw, hSD, htb, htb2⟩
    exact glsSpec hc hPot hB hGL G hx out hout hout2
end CatalyticMatching.Impl
end


