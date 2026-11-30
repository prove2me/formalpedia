-- Prove2me | Definitions.hex_18.hex_be.Def_CMatch_IMB
-- name    : CMatch_IMB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:53:44.086939+00:00
-- url     : https://prove2.me/theorems/18bedb64-6fe3-5d4b-bdef-3c0098d1d7d3
-- title:
--   Catalytic matching: improvement search (part 2)
-- statement:
--   Second part of the verified improvement search: the middle loop over edges. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_d1.hex_f9.Def_CMatch_IMA

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR}
  {rf re ry rk ru : Reg} {ob rb : ℕ}
def JI (x : List Bool) (w n : ℕ) (s0 : St NR) (rf re ry rk ru : Reg) (ob rb : ℕ) (sI : St NR) (i j : ℕ)
    (s : St NR) : Prop :=
  FS x w (ModL (jList ob rf re ry rk ru) rb) sI s ∧
  OutInv x s0.cat n (opar s0) (fun e' _ => Cov n i j e') rf re ry rk ru s
set_option maxHeartbeats 1000000 in
theorem jStep (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) (sI : St NR) (i : ℕ)
    (hIt : FS x w (ModTop rf re ry rk ru ob rb) s0 sI) (hi : i < (opar s0).N) (hI : sI.reg (fI ob) = i)
    (hEb : sI.reg (fEb ob) = i * gN2 n) (hr0 : sI.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank)
    (hN : sI.reg RDim = (opar s0).N) (hY : sI.reg RY = gY n) :
    ∀ j s, j < (opar s0).N → JI x w n s0 rf re ry rk ru ob rb sI i j s → s.reg (fJ ob) = j →
      s.reg RDim = (opar s0).N →
      Terminates x w (jBody R ent1 rf re ry rk ru ob rb) s
        (fun s' => JI x w n s0 rf re ry rk ru ob rb sI i (j + 1) s' ∧ s'.reg (fJ ob) = j ∧
          s'.reg RDim = (opar s0).N)
        (jBodyCost (opar s0).N (gY n) (RCost x w n s0) (entCost x.length s0.cat.length w)) := by
  intro j s hj hJ hju hNs
  obtain ⟨hF, hO⟩ := hJ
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
  have hw1 : 1 ≤ w := w_pos_of_wide hc.hS.2.2.2.2.2.2
  have h1w : 1 % 2 ^ w = 1 := one_mod_pow hw1
  have hNn : (opar s0).N ≤ gN2 n := by have := hc.hP.N_le; unfold gN2; omega
  have hS2 : (gN2 n) * (gN2 n) < 2 ^ w := gN2_sq_lt hc.hS.2.2.2.2.2.2
  have hjl : ∀ r ∈ jList ob rf re ry rk ru, ModTop rf re ry rk ru ob rb r := by
    intro r hr
    simp only [jList, yList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl is5_RPe
    · exact Or.inl is5_RPi
    · exact Or.inl is5_RPy
    · exact Or.inl is5_RZf
    · exact Or.inl is5_RZu
    all_goals first
      | exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
      | exact Or.inr (Or.inl (by simp))
  have hFt := FS.top hIt hF hjl
  have gJ : ∀ q : Reg, (∀ r ∈ jList ob rf re ry rk ru, q.val ≠ r.val) → ¬ Scr rb rTot q →
      s.reg q = sI.reg q := fun q h1 h2 => hF.get h1 h2
  have hsI : s.reg (fI ob) = i := by
    rw [gJ _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 4 (by norm_num))]; exact hI
  have hsEb : s.reg (fEb ob) = i * gN2 n := by
    rw [gJ _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 6 (by norm_num))]; exact hEb
  have hsR0 : s.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    exact (gJ _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 3 (by norm_num))).trans hr0
  have hsY : s.reg RY = gY n := by
    rw [gJ _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))]; exact hY
  have hskip : ∀ s', FS x w (ModL (jList ob rf re ry rk ru) rb) s s' →
      (∀ q ∈ [rf, re, ry, rk, ru], s'.reg q = s.reg q) → s'.reg (fJ ob) = j →
      s'.reg RDim = (opar s0).N → ¬ ValidPos x s0.cat n (opar s0) (i * gN2 n + j) →
      JI x w n s0 rf re ry rk ru ob rb sI i (j + 1) s' ∧ s'.reg (fJ ob) = j ∧ s'.reg RDim = (opar s0).N := by
    intro s' hF' hr hj' hN' hnv
    refine ⟨⟨hF.trans hF', hO.mono ?_ hr⟩, hj', hN'⟩
    rintro e' y' ⟨i', j', hj'', rfl, hlt⟩ hval _ _
    rcases hlt with h | ⟨rfl, h⟩
    · exact Or.inl ⟨i', j', hj'', rfl, Or.inl h⟩
    · rcases Nat.lt_or_ge j' j with h2 | h2
      · exact Or.inl ⟨i', j', hj'', rfl, Or.inr ⟨rfl, h2⟩⟩
      · have : j' = j := by omega
        subst this; exact absurd hval hnv
  refine Terminates.mono (B := (8 + (entCost x.length s0.cat.length w +
    ((1 + (gY n + 1) * (yBodyCost (opar s0).N (RCost x w n s0) + 2)) + 1))) + 1) ?_ (fun _ h => h)
    (by unfold jBodyCost; omega)
  unfold jBody
  refine Terminates.ite (B := 8 + (entCost x.length s0.cat.length w +
    ((1 + (gY n + 1) * (yBodyCost (opar s0).N (RCost x w n s0) + 2)) + 1))) (fun hlt => ?_) (fun hlt => ?_)
  swap
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hsI, hju] at hlt
    refine Terminates.skip (hskip s (FS.refl _ hF.rok hF.hd) (fun _ _ => rfl) hju hNs ?_)
    intro hval
    have := validPos_eq hNn (by omega) rfl hval
    omega
  simp only [Cond.eval, decide_eq_true_eq, hsI, hju] at hlt
  unfold jInner
  refine (Terminates.ops' (jOps1 ob) s (fun s1 => FS x w (ModL [fE ob, RPe, RPi, RPy, RZf] rb) s s1 ∧
      s1.reg (fE ob) = i * gN2 n + j ∧ s1.reg RPe = 1 ∧ s1.reg RPi = i * gN2 n + j ∧ s1.reg RPy = 1 ∧
      s1.reg RZf = 0) ?_).seq (fun s1 h1 => ?_)
  · refine ⟨FS.opsL _ hF.rok hF.hd ?_, ?_⟩
    · intro o ho; simp only [jOps1, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    · have hig := pair_lt_sq (lt_of_lt_of_le hi hNn) (lt_of_lt_of_le hj hNn)
      have hv' : (i * gN2 n + j) % 2 ^ w = i * gN2 n + j := Nat.mod_eq_of_lt (by omega)
      obtain ⟨v1, v2, v3, v4, v5⟩ := jOps1_vals (x := x) (w := w) ob hob hob2 s h1w
      rw [hsEb, hju, hv'] at v1 v3
      exact ⟨v1, v2, v3, v4, v5⟩
  obtain ⟨hF1, h1e, h1pe, h1pi, h1py, h1zf⟩ := h1
  have hF1t : FS x w (ModTop rf re ry rk ru ob rb) s0 s1 :=
    FS.top hFt hF1 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                       rcases hr with rfl | rfl | rfl | rfl | rfl
                       · exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
                       · exact Or.inl is5_RPe
                       · exact Or.inl is5_RPi
                       · exact Or.inl is5_RPy
                       · exact Or.inl is5_RZf)
  have g1 : ∀ q : Reg, (∀ r ∈ [fE ob, RPe, RPi, RPy, RZf], q.val ≠ r.val) → ¬ Scr rb rTot q →
      s1.reg q = s.reg q := fun q h1 h2 => hF1.get h1 h2
  have h1I : s1.reg (fI ob) = i := by
    rw [g1 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 4 (by norm_num))]; exact hsI
  have h1J : s1.reg (fJ ob) = j := by
    rw [g1 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 5 (by norm_num))]; exact hju
  refine (hc.ent hF1t (by omega) (by omega) (by have := gY_le_B n; unfold gY at this; omega)
    (by rw [h1I]; omega) (by rw [h1J]; exact hj)).seq (fun s2 h2 => ?_)
  obtain ⟨h2v, h2sh, hF2⟩ := h2
  rw [h1pe, h1pi, h1py, h1zf, h1I, h1J, h2sh] at h2v
  have hadj : entVal (s2.reg (fOsg ob)) (s2.reg (fOmag ob)) 0 =
      (if adjM x s0.cat n (gN2 n) (opar s0) i j then 1 else 0 : ℤ) := by
    rw [h2v]; exact tutteZ_probe x s0.cat n (opar s0) i j _ hlt
  have hzero := entVal_zero_iff _ _ _ hadj
  have g2 : ∀ q : Reg, (∀ r ∈ [fE ob, RPe, RPi, RPy, RZf, fOsg ob, fOmag ob, fOsh ob], q.val ≠ r.val) →
      ¬ Scr rb rTot q → s2.reg q = s.reg q := by
    intro q h1 h2
    rw [hF2.get (fun r hr => h1 r (List.mem_append_right [fE ob, RPe, RPi, RPy, RZf] hr)) h2,
      g1 q (fun r hr => h1 r (List.mem_append_left [fOsg ob, fOmag ob, fOsh ob] hr)) h2]
  have hF12 : FS x w (ModL (jList ob rf re ry rk ru) rb) s s2 :=
    (hF1.mono (ModL_sub (by simp [jList, yList]))).trans (hF2.mono (ModL_sub (by simp [jList, yList])))
  have gO : ∀ q ∈ [rf, re, ry, rk, ru], s2.reg q = s.reg q := by
    intro q hq
    have h' := hout q hq
    unfold Scr at h'
    exact g2 q (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) h'.2.2
  have h2J : s2.reg (fJ ob) = j := by
    rw [g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 5 (by norm_num))]; exact hju
  have h2N : s2.reg RDim = (opar s0).N := by
    rw [g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))]; exact hNs
  refine Terminates.ite (B := 1 + (gY n + 1) * (yBodyCost (opar s0).N (RCost x w n s0) + 2))
    (fun hz => ?_) (fun hz => ?_)
  · simp only [Cond.eval, beq_iff_eq] at hz
    refine Terminates.skip (hskip s2 hF12 gO h2J h2N ?_)
    intro hval
    have e1 := (validPos_eq hNn (by omega) rfl hval).2.2
    have e2 := hzero.mp hz
    rw [e1] at e2; exact absurd e2 (by decide)
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hz
    have hadjT : adjM x s0.cat n (gN2 n) (opar s0) i j = true := by
      by_contra h; simp at h; exact hz (hzero.mpr h)
    have hval : ValidPos x s0.cat n (opar s0) (i * gN2 n + j) := ⟨i, j, hlt, hj, rfl, hadjT⟩
    refine (Terminates.ops' [.clr (fK ob)] s2 (fun s3 => s3 = setReg s2 (fK ob) 0)
      (by simp [CatalyticMatching.Impl.runOps, Op.sem])).seq (fun s3 h3 => ?_) |>.mono (fun _ h => h) le_rfl
    subst h3
    have hF3 : FS x w (ModL [fK ob] rb) s2 (setReg s2 (fK ob) 0) :=
      (FS.refl _ hF2.rok hF2.hd).setReg (by simp [ModL]) (by positivity)
    have l3 : ∀ r ∈ [fOsg ob, fOmag ob, fOsh ob], ModTop rf re ry rk ru ob rb r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
    have l4 : ∀ r ∈ [fK ob], ModTop rf re ry rk ru ob rb r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr]; exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
    have hF3t : FS x w (ModTop rf re ry rk ru ob rb) s0 (setReg s2 (fK ob) 0) :=
      FS.top (FS.top hF1t hF2 l3) hF3 l4
    have ne8 : ∀ q : Reg, q.val ≠ ob + 8 → (setReg s2 (fK ob) 0).reg q = s2.reg q := by
      intro q hq; apply setReg_reg_ne; intro h; rw [h, hv 8 (by norm_num)] at hq; exact hq rfl
    have hY2 : (setReg s2 (fK ob) 0).reg RY = gY n := by
      rw [ne8 _ (by simp; omega), g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp))]
      exact hsY
    have hYl := Terminates.forUp2 (x := x) (w := w) (i := fK ob) (n := RY)
      (body := yBody R ent1 rf re ry rk ru ob rb)
      (YI x w n s0 rf re ry rk ru ob rb (setReg s2 (fK ob) 0) (i * gN2 n + j) (fun e' _ => Cov n i j e'))
      (gY n) (yBodyCost (opar s0).N (RCost x w n s0))
      (by have := B_lt_w hc.hS.2.2.2.2.2.2; have := gY_le_B n; omega)
      (by intro h; have := congrArg Fin.val h; rw [hv 8 (by norm_num)] at this; simp at this; omega)
      (by
        intro k s' hk hI' _
        obtain ⟨hF', hO'⟩ := hI'
        refine ⟨hF'.setReg (by simp [ModL, yList]) (by
          have := B_lt_w hc.hS.2.2.2.2.2.2; have := gY_le_B n; omega), hO'.mono
          (fun e y h _ _ _ => Or.inl h) ?_⟩
        intro q hq
        apply setReg_reg_ne
        intro h; have := (hout q hq).2.1; rw [h] at this; exact this (oR_scr (by norm_num) hob2))
      (yStep hc (setReg s2 (fK ob) 0) (i * gN2 n + j) (fun e' _ => Cov n i j e') hF3t hval
        ((ne8 _ (by rw [hv 7 (by norm_num)]; omega)).trans ((hF2.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 7 (by norm_num))).trans h1e))
        ((ne8 _ (by rw [hv 3 (by norm_num)]; omega)).trans
          ((g2 _ (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 3 (by norm_num))).trans hsR0))
        (by rw [ne8 _ (by simp; omega)]; exact h2N))
      0 (setReg s2 (fK ob) 0) (Nat.zero_le _)
      ⟨FS.refl _ hF3t.rok hF3t.hd, hO.mono (fun e' y' h _ h1 _ => by
          rcases h with h | ⟨_, h2⟩
          · exact Or.inl h
          · omega) (fun q hq => by
            rw [ne8 q (by have := (hout q hq).2.1; unfold Scr at this; omega)]; exact gO q hq)⟩
      (by simp) hY2
    refine hYl.mono ?_ (by simp)
    rintro s' ⟨⟨hF', hO'⟩, hk', hY'⟩
    have hFall : FS x w (ModL (jList ob rf re ry rk ru) rb) s s' :=
      (hF12.trans (hF3.mono (ModL_sub (by simp [jList, yList])))).trans
        (hF'.mono (ModL_sub (fun r hr => List.mem_append_left _ hr)))
    refine ⟨⟨hF.trans hFall, hO'.mono ?_ (fun _ _ => rfl)⟩, ?_, ?_⟩
    · rintro e' y' ⟨i', j', hj'', rfl, hlt'⟩ hval' h1 h2
      rcases hlt' with h | ⟨rfl, h⟩
      · exact Or.inl (Or.inl ⟨i', j', hj'', rfl, Or.inl h⟩)
      · rcases Nat.lt_or_ge j' j with h3 | h3
        · exact Or.inl (Or.inl ⟨i', j', hj'', rfl, Or.inr ⟨rfl, h3⟩⟩)
        · have : j' = j := by omega
          subst this; exact Or.inl (Or.inr ⟨rfl, h2⟩)
    · rw [hF'.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nS 5 (by norm_num)),
        ne8 _ (by rw [hv 5 (by norm_num)]; omega)]; exact h2J
    · rw [hF'.get (by ((simp (disch := norm_num) only [jList, yList, uList, iList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, oR_val' hob2, RPe_val, RPi_val, RPy_val, RZf_val, RZu_val, im_RDim_val, RY_val, RN2_val, ne_eq, and_true, forall_eq_or_imp, forall_eq, List.mem_nil_iff, false_imp_iff, implies_true] <;> omega))) (nSp _ (by simp)),
        ne8 _ (by simp; omega)]; exact h2N
end
end CatalyticMatching.Impl
end


