-- Prove2me | Definitions.hex_e9.hex_73.Def_OptCorrEqEFG_T5K_CIA
-- name    : OptCorrEqEFG_T5K_CIA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:33.062313+00:00
-- url     : https://prove2.me/theorems/e9730637-48d1-57ed-bda8-778d6b714079
-- title:
--   Theorem 5 proof library: circuit wires as fractions
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the representation of every circuit wire on the domain as a fraction with positive denominator, its positive and negative parts, and bounds on their size.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_20.hex_63.Def_OptCorrEqEFG_T5K_LPB
import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
section PK_Sol5_CIRC_A
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal OnlineCRS.Combine
def grun {α : Type} (f : List α → AlgOp → α) : List α → List AlgOp → List α
  | w, [] => w
  | w, op :: ops => grun f (w ++ [f w op]) ops
theorem runOps_eq (w : List ℝ) (ops : List AlgOp) :
    runOps w ops = grun (fun w op => op.eval w) w ops := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih => simp only [runOps, grun, ih]
theorem grun_append {α : Type} (f : List α → AlgOp → α) (w : List α) (ops : List AlgOp) :
    ∃ t, grun f w ops = w ++ t ∧ t.length = ops.length := by
  induction ops generalizing w with
  | nil => exact ⟨[], by simp [grun]⟩
  | cons op ops ih =>
    obtain ⟨t, ht, hl⟩ := ih (w ++ [f w op])
    exact ⟨f w op :: t, by simp [grun, ht], by simp [hl]⟩
theorem grun_length {α : Type} (f : List α → AlgOp → α) (w : List α) (ops : List AlgOp) :
    (grun f w ops).length = w.length + ops.length := by
  obtain ⟨t, ht, hl⟩ := grun_append f w ops
  rw [ht, List.length_append, hl]
theorem grun_getD_lt {α : Type} (f : List α → AlgOp → α) (w : List α) (ops : List AlgOp)
    (i : ℕ) (hi : i < w.length) (d : α) : (grun f w ops).getD i d = w.getD i d := by
  obtain ⟨t, ht, _⟩ := grun_append f w ops
  rw [ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
theorem grun_getD_op {α : Type} (f : List α → AlgOp → α) (w : List α) (ops : List AlgOp)
    (idx : ℕ) (h : idx < ops.length) (d : α) :
    (grun f w ops).getD (w.length + idx) d =
      f ((grun f w ops).take (w.length + idx)) ops[idx] := by
  induction ops generalizing w idx with
  | nil => simp at h
  | cons op ops ih =>
    cases idx with
    | zero =>
      simp only [grun, Nat.add_zero, List.getElem_cons_zero]
      obtain ⟨t, ht, _⟩ := grun_append f (w ++ [f w op]) ops
      rw [ht]
      simp [List.getD_eq_getElem?_getD, List.take_append_of_le_length]
    | succ idx =>
      simp only [grun, List.getElem_cons_succ]
      have h' : idx < ops.length := by simpa using h
      have := ih (w ++ [f w op]) idx h'
      simp only [List.length_append, List.length_singleton] at this
      rw [show w.length + (idx + 1) = w.length + 1 + idx by omega]
      exact this
def ReadsOnly {α : Type} (f : List α → AlgOp → α) (d : α) : Prop :=
  ∀ (N : ℕ) (op : AlgOp) (l l' : List α), op.ReadsBelow N →
    (∀ i < N, l.getD i d = l'.getD i d) → f l op = f l' op
theorem grun_getD_op' {α : Type} (f : List α → AlgOp → α) (d : α) (hf : ReadsOnly f d)
    (w : List α) (ops : List AlgOp) (idx : ℕ) (h : idx < ops.length)
    (hr : ops[idx].ReadsBelow (w.length + idx)) :
    (grun f w ops).getD (w.length + idx) d = f (grun f w ops) ops[idx] := by
  rw [grun_getD_op f w ops idx h d]
  apply hf _ _ _ _ hr
  intro i hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
theorem eval_readsOnly : ReadsOnly (fun (w : List ℝ) (op : AlgOp) => op.eval w) 0 := by
  intro N op l l' hr hl
  cases op with
  | const q => rfl
  | add i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
  | sub i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
  | mul i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
  | div i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
  | min i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
  | max i j => simp only [AlgOp.ReadsBelow] at hr; simp only [AlgOp.eval, hl _ hr.1, hl _ hr.2]
theorem encodeNum_bound (m : Num) : (m : ℕ) < 2 ^ (Computability.encodeNum m).length := by
  cases m with
  | zero => simp [Computability.encodeNum]
  | pos p =>
    simp only [Computability.encodeNum]
    induction p with
    | one => simp [Computability.encodePosNum]
    | bit0 p ih =>
      simp only [Computability.encodePosNum, List.length_cons, pow_succ]
      have : ((Num.pos (PosNum.bit0 p)) : ℕ) = 2 * ((Num.pos p) : ℕ) := by
        simp [Num.cast_pos, PosNum.cast_bit0]; ring
      rw [this]; omega
    | bit1 p ih =>
      simp only [Computability.encodePosNum, List.length_cons, pow_succ]
      have : ((Num.pos (PosNum.bit1 p)) : ℕ) = 2 * ((Num.pos p) : ℕ) + 1 := by
        simp [Num.cast_pos, PosNum.cast_bit1]; ring
      rw [this]; omega
theorem encNat_bound (k : ℕ) : k < 2 ^ (encNat k).length := by
  have := encodeNum_bound (k : Num)
  simpa [encNat, Computability.encodeNat] using this
theorem rat_abs_le_enc (q : ℚ) : |(q : ℝ)| ≤ 2 ^ (fRat q).length := by
  have h1 : q.num.natAbs < 2 ^ (encNat q.num.natAbs).length := encNat_bound _
  have hlen : (encNat q.num.natAbs).length ≤ (fRat q).length := by
    simp [fRat, frame, encRat, encInt]; omega
  have h2 : (q.num.natAbs : ℝ) ≤ 2 ^ (fRat q).length := by
    have : q.num.natAbs ≤ 2 ^ (fRat q).length :=
      (le_of_lt h1).trans (Nat.pow_le_pow_right (by norm_num) hlen)
    exact_mod_cast this
  have h3 : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
    have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    rw [show (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) by exact_mod_cast (Rat.num_div_den q).symm]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < q.den)]
    rw [div_le_iff₀ (by positivity)]
    have : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; nlinarith [abs_nonneg (q.num : ℝ)]
  exact h3.trans h2
theorem const_bound (I : BasicData) (q : ℚ) (hq : AlgOp.const q ∈ I.circ.ops) :
    |(q : ℝ)| ≤ 2 ^ Lsz I := by
  refine (rat_abs_le_enc q).trans (pow_le_pow_right₀ (by norm_num) ?_)
  have h1 : (fRat q).length ≤ (encAlgOp (AlgOp.const q)).length := by
    simp [encAlgOp, AlgOp.code]; omega
  have h2 : (encAlgOp (AlgOp.const q)).length ≤ (I.circ.ops.flatMap encAlgOp).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hq, rfl⟩)
  have h3 : (I.circ.ops.flatMap encAlgOp).length ≤ (encBasicData I).length := by
    simp [encBasicData, fList]; omega
  simp only [Lsz]; omega
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_A

section PK_Sol5_CIRC_P
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal
abbrev P4 := ℝ × ℝ × ℝ × ℝ
def sprod (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def Nf (p : P4) : ℝ × ℝ := (p.1, p.2.1)
def Mf (p : P4) : ℝ × ℝ := (p.2.2.1, p.2.2.2)
def mk (N M : ℝ × ℝ) : P4 := (N.1, N.2, M.1, M.2)
def sv (a : ℝ × ℝ) : ℝ := a.1 - a.2
@[simp] theorem Nf_mk (N M : ℝ × ℝ) : Nf (mk N M) = N := rfl
@[simp] theorem Mf_mk (N M : ℝ × ℝ) : Mf (mk N M) = M := rfl
theorem sv_sprod (a b : ℝ × ℝ) : sv (sprod a b) = sv a * sv b := by
  simp only [sv, sprod]; ring
noncomputable def pstep (w : List P4) : AlgOp → P4
  | AlgOp.const q => (((max q 0 : ℚ) : ℝ), ((max (-q) 0 : ℚ) : ℝ), 1, 0)
  | AlgOp.add i j =>
    let a := w.getD i 0; let b := w.getD j 0
    let U := sprod (Nf a) (Mf b); let V := sprod (Nf b) (Mf a)
    mk (U.1 + V.1, U.2 + V.2) (sprod (Mf a) (Mf b))
  | AlgOp.sub i j =>
    let a := w.getD i 0; let b := w.getD j 0
    let U := sprod (Nf a) (Mf b); let V := sprod (Nf b) (Mf a)
    mk (U.1 + V.2, U.2 + V.1) (sprod (Mf a) (Mf b))
  | AlgOp.mul i j =>
    let a := w.getD i 0; let b := w.getD j 0
    mk (sprod (Nf a) (Nf b)) (sprod (Mf a) (Mf b))
  | AlgOp.div i j =>
    let a := w.getD i 0; let b := w.getD j 0
    mk (sprod (sprod (Nf a) (Mf b)) (Nf b)) (sprod (sprod (Mf a) (Nf b)) (Nf b))
  | AlgOp.max i j =>
    let a := w.getD i 0; let b := w.getD j 0
    let U := sprod (Nf a) (Mf b); let V := sprod (Nf b) (Mf a)
    mk (max (U.1 + V.2) (V.1 + U.2), U.2 + V.2) (sprod (Mf a) (Mf b))
  | AlgOp.min i j =>
    let a := w.getD i 0; let b := w.getD j 0
    let U := sprod (Nf a) (Mf b); let V := sprod (Nf b) (Mf a)
    mk (min (U.1 + V.2) (V.1 + U.2), U.2 + V.2) (sprod (Mf a) (Mf b))
theorem pstep_readsOnly : ReadsOnly pstep 0 := by
  intro N op l l' hr hl
  cases op with
  | const q => rfl
  | add i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
  | sub i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
  | mul i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
  | div i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
  | min i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
  | max i j => simp only [AlgOp.ReadsBelow] at hr; simp only [pstep, hl _ hr.1, hl _ hr.2]
section
variable (I : BasicData) (y : Fin I.circ.n → ℝ)
noncomputable def inP : List P4 := List.ofFn fun j => (y j + (Bq I : ℝ), (Bq I : ℝ), 1, 0)
noncomputable def parts : List P4 := grun pstep (inP I y) I.circ.ops
noncomputable def pt (k : ℕ) : P4 := (parts I y).getD k 0
theorem pt_input (k : ℕ) (hk : k < I.circ.n) :
    pt I y k = (y ⟨k, hk⟩ + (Bq I : ℝ), (Bq I : ℝ), 1, 0) := by
  unfold pt parts
  rw [grun_getD_lt _ _ _ _ (by simp [inP]; exact hk)]
  simp [inP, List.getD_eq_getElem?_getD, hk]
theorem pt_op (hw : I.circ.WellFormed) (idx : ℕ) (h : idx < I.circ.ops.length) :
    pt I y (I.circ.n + idx) = pstep (parts I y) I.circ.ops[idx] := by
  unfold pt parts
  have hl : (inP I y).length = I.circ.n := by simp [inP]
  have := grun_getD_op' pstep 0 pstep_readsOnly (inP I y) I.circ.ops idx h (by rw [hl]; exact hw.1 idx h)
  rw [hl] at this
  exact this
theorem wire_input (k : ℕ) (hk : k < I.circ.n) : (I.circ.wires y).getD k 0 = y ⟨k, hk⟩ := by
  unfold AlgCircuit.wires
  rw [runOps_eq, grun_getD_lt _ _ _ _ (by simpa using hk)]
  simp [List.getD_eq_getElem?_getD, hk]
theorem wire_op (hw : I.circ.WellFormed) (idx : ℕ) (h : idx < I.circ.ops.length) :
    (I.circ.wires y).getD (I.circ.n + idx) 0 = I.circ.ops[idx].eval (I.circ.wires y) := by
  unfold AlgCircuit.wires
  rw [runOps_eq]
  have hl : (List.ofFn y).length = I.circ.n := by simp
  have := grun_getD_op' (fun (w : List ℝ) (op : AlgOp) => op.eval w) 0 eval_readsOnly
    (List.ofFn y) I.circ.ops idx h (by rw [hl]; exact hw.1 idx h)
  rw [hl] at this
  exact this
end
theorem max_parts (a b c d : ℝ) : max (a + d) (c + b) - (b + d) = max (a - b) (c - d) := by
  rcases le_total (a + d) (c + b) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring
theorem min_parts (a b c d : ℝ) : min (a + d) (c + b) - (b + d) = min (a - b) (c - d) := by
  rcases le_total (a + d) (c + b) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring
theorem parts_sem (I : BasicInst) (y : Fin I.1.circ.n → ℝ) (hy : y ∈ I.1.dom) :
    ∀ k < I.1.circ.n + I.1.circ.ops.length,
      0 < sv (Mf (pt I.1 y k)) ∧
      (I.1.circ.wires y).getD k 0 = sv (Nf (pt I.1 y k)) / sv (Mf (pt I.1 y k)) := by
  have hw := I.2.wellFormed
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  by_cases hkn : k < I.1.circ.n
  · rw [pt_input _ _ _ hkn, wire_input _ _ _ hkn]
    simp [sv, Nf, Mf]
  · obtain ⟨idx, rfl⟩ : ∃ idx, k = I.1.circ.n + idx := ⟨k - I.1.circ.n, by omega⟩
    have hidx : idx < I.1.circ.ops.length := by omega
    rw [pt_op _ _ hw idx hidx, wire_op _ _ hw idx hidx]
    have hr := hw.1 idx hidx
    have hmem : I.1.circ.ops[idx] ∈ I.1.circ.ops := List.getElem_mem hidx
    generalize I.1.circ.ops[idx] = op at hr hmem
    cases op with
    | const q =>
      simp only [pstep, AlgOp.eval, sv, Nf, Mf]
      refine ⟨by norm_num, ?_⟩
      push_cast
      rcases le_total (q : ℝ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    | add i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      refine ⟨by rw [sv_sprod]; positivity, ?_⟩
      rw [hi, hj, sv_sprod]
      have e : sv ((sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))).1 +
          (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))).1,
          (sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))).2 +
          (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))).2) =
          sv (sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))) +
          sv (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))) := by
        simp only [sv]; ring
      rw [e, sv_sprod, sv_sprod]
      field_simp
    | sub i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      refine ⟨by rw [sv_sprod]; positivity, ?_⟩
      rw [hi, hj, sv_sprod]
      have e : sv ((sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))).1 +
          (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))).2,
          (sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))).2 +
          (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))).1) =
          sv (sprod (Nf ((parts I.1 y).getD i 0)) (Mf ((parts I.1 y).getD j 0))) -
          sv (sprod (Nf ((parts I.1 y).getD j 0)) (Mf ((parts I.1 y).getD i 0))) := by
        simp only [sv]; ring
      rw [e, sv_sprod, sv_sprod]
      field_simp
    | mul i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      refine ⟨by rw [sv_sprod]; positivity, ?_⟩
      rw [hi, hj, sv_sprod, sv_sprod]
      field_simp
    | div i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      have hne := I.2.definedOn y hy i j hmem
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      rw [hj] at hne
      have hNj : sv (Nf ((parts I.1 y).getD j 0)) ≠ 0 := by
        intro h0; apply hne; rw [h0, zero_div]
      refine ⟨by rw [sv_sprod, sv_sprod, mul_assoc]; exact mul_pos hMi (mul_self_pos.2 hNj), ?_⟩
      rw [hi, hj, sv_sprod, sv_sprod, sv_sprod, sv_sprod]
      field_simp
    | max i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      refine ⟨by rw [sv_sprod]; positivity, ?_⟩
      rw [hi, hj, sv_sprod]
      set a := Nf ((parts I.1 y).getD i 0)
      set b := Mf ((parts I.1 y).getD i 0)
      set c := Nf ((parts I.1 y).getD j 0)
      set d := Mf ((parts I.1 y).getD j 0)
      have e : sv (max ((sprod a d).1 + (sprod c b).2) ((sprod c b).1 + (sprod a d).2),
          (sprod a d).2 + (sprod c b).2) = max (sv (sprod a d)) (sv (sprod c b)) := by
        simp only [sv]; exact max_parts _ _ _ _
      rw [e, sv_sprod, sv_sprod]
      have hbd : 0 < sv b * sv d := mul_pos hMi hMj
      rw [show sv a / sv b = (sv a * sv d) / (sv b * sv d) by field_simp,
        show sv c / sv d = (sv c * sv b) / (sv b * sv d) by field_simp,
        max_div_div_right hbd.le]
    | min i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hMi, hi⟩ := ih i (by omega) (by omega)
      obtain ⟨hMj, hj⟩ := ih j (by omega) (by omega)
      simp only [pstep, AlgOp.eval, Nf_mk, Mf_mk]
      simp only [pt] at hMi hi hMj hj
      refine ⟨by rw [sv_sprod]; positivity, ?_⟩
      rw [hi, hj, sv_sprod]
      set a := Nf ((parts I.1 y).getD i 0)
      set b := Mf ((parts I.1 y).getD i 0)
      set c := Nf ((parts I.1 y).getD j 0)
      set d := Mf ((parts I.1 y).getD j 0)
      have e : sv (min ((sprod a d).1 + (sprod c b).2) ((sprod c b).1 + (sprod a d).2),
          (sprod a d).2 + (sprod c b).2) = min (sv (sprod a d)) (sv (sprod c b)) := by
        simp only [sv]; exact min_parts _ _ _ _
      rw [e, sv_sprod, sv_sprod]
      have hbd : 0 < sv b * sv d := mul_pos hMi hMj
      rw [show sv a / sv b = (sv a * sv d) / (sv b * sv d) by field_simp,
        show sv c / sv d = (sv c * sv b) / (sv b * sv d) by field_simp,
        min_div_div_right hbd.le]
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_P

section PK_Sol5_CIRC_B
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal
def InB (X : ℝ) (a : ℝ × ℝ) : Prop := 0 ≤ a.1 ∧ a.1 ≤ X ∧ 0 ≤ a.2 ∧ a.2 ≤ X
theorem InB.mono {X Y : ℝ} {a : ℝ × ℝ} (h : InB X a) (hXY : X ≤ Y) : InB Y a :=
  ⟨h.1, h.2.1.trans hXY, h.2.2.1, h.2.2.2.trans hXY⟩
theorem InB.nonneg {X : ℝ} {a : ℝ × ℝ} (h : InB X a) : 0 ≤ X := h.1.trans h.2.1
theorem sprod_inB {X Y : ℝ} {a b : ℝ × ℝ} (ha : InB X a) (hb : InB Y b) :
    InB (2 * X * Y) (sprod a b) := by
  obtain ⟨a1, a1', a2, a2'⟩ := ha
  obtain ⟨b1, b1', b2, b2'⟩ := hb
  simp only [sprod]
  refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> nlinarith [mul_le_mul a1' b1' b1 (a1.trans a1'),
    mul_le_mul a2' b2' b2 (a2.trans a2'), mul_le_mul a1' b2' b2 (a1.trans a1'),
    mul_le_mul a2' b1' b1 (a2.trans a2')]
theorem add_inB {X Y : ℝ} {a b : ℝ × ℝ} (ha : InB X a) (hb : InB Y b) :
    InB (X + Y) (a.1 + b.1, a.2 + b.2) := by
  obtain ⟨a1, a1', a2, a2'⟩ := ha
  obtain ⟨b1, b1', b2, b2'⟩ := hb
  exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
theorem addx_inB {X Y : ℝ} {a b : ℝ × ℝ} (ha : InB X a) (hb : InB Y b) :
    InB (X + Y) (a.1 + b.2, a.2 + b.1) := by
  obtain ⟨a1, a1', a2, a2'⟩ := ha
  obtain ⟨b1, b1', b2, b2'⟩ := hb
  exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
def InB4 (X : ℝ) (p : P4) : Prop := InB X (Nf p) ∧ InB X (Mf p)
def cE (I : BasicData) : ℕ := bexp I + Lsz I + 2
noncomputable def bnd (I : BasicData) (k : ℕ) : ℝ := 2 ^ (cE I * 3 ^ k - 1)
theorem cE_pos (I : BasicData) : 1 ≤ cE I * 3 ^ 0 := by simp [cE]
theorem cE3_pos (I : BasicData) (k : ℕ) : 1 ≤ cE I * 3 ^ k := by
  have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have : 2 ≤ cE I := by simp [cE]
  nlinarith
theorem one_le_bnd (I : BasicData) (k : ℕ) : 1 ≤ bnd I k := one_le_pow₀ (by norm_num)
theorem bnd_mono (I : BasicData) {k l : ℕ} (h : k ≤ l) : bnd I k ≤ bnd I l := by
  unfold bnd
  apply pow_le_pow_right₀ (by norm_num)
  have : 3 ^ k ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) h
  have := Nat.mul_le_mul_left (cE I) this
  omega
theorem bnd_step (I : BasicData) (k : ℕ) : 4 * bnd I k ^ 3 ≤ bnd I (k + 1) := by
  unfold bnd
  have h1 := cE3_pos I k
  rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  apply le_of_eq
  congr 1
  rw [pow_succ]
  have : cE I * (3 ^ k * 3) = 3 * (cE I * 3 ^ k) := by ring
  rw [this]; omega
theorem B_le_bnd0 (I : BasicData) : 2 * (Bq I : ℝ) ≤ bnd I 0 := by
  unfold bnd Bq; push_cast
  rw [show (2 : ℝ) * 2 ^ bexp I = 2 ^ (bexp I + 1) by ring]
  apply pow_le_pow_right₀ (by norm_num)
  simp [cE]
theorem L_le_bnd0 (I : BasicData) : (2 : ℝ) ^ Lsz I ≤ bnd I 0 := by
  unfold bnd
  apply pow_le_pow_right₀ (by norm_num)
  simp [cE]; omega
theorem Bq_pos (I : BasicData) : (0 : ℝ) < Bq I := by unfold Bq; push_cast; positivity
theorem one_le_Bq (I : BasicData) : (1 : ℝ) ≤ Bq I := by
  unfold Bq; push_cast; exact one_le_pow₀ (by norm_num)
noncomputable def tt (I : BasicData) : ℝ := (1 / 2) ^ (2 ^ Dexp I)
theorem tt_pos (I : BasicData) : 0 < tt I := by unfold tt; positivity
theorem tt_le_one (I : BasicData) : tt I ≤ 1 := by
  unfold tt; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem exp_bound (I : BasicData) : bexp I + 1 + (cE I * 3 ^ K I - 1) ≤ 2 ^ Dexp I := by
  have h3 : 3 ^ K I ≤ 4 ^ K I := Nat.pow_le_pow_left (by norm_num) _
  have hc : cE I + bexp I + 1 ≤ 2 ^ (bexp I + Lsz I + 8) := by
    have := Nat.lt_two_pow_self (n := bexp I + Lsz I + 7)
    have h2 : 2 ^ (bexp I + Lsz I + 8) = 2 * 2 ^ (bexp I + Lsz I + 7) := by ring
    simp only [cE]; omega
  have hD : 2 ^ Dexp I = 4 ^ K I * 2 ^ (bexp I + Lsz I + 8) := by
    unfold Dexp
    rw [show 2 * K I + bexp I + Lsz I + 8 = 2 * K I + (bexp I + Lsz I + 8) by ring, pow_add,
      pow_mul]; norm_num
  have h1 : 1 ≤ 4 ^ K I := Nat.one_le_pow _ _ (by norm_num)
  rw [hD]
  have : cE I * 3 ^ K I + bexp I + 1 ≤ (cE I + bexp I + 1) * 4 ^ K I := by
    have := Nat.mul_le_mul_left (cE I) h3
    nlinarith
  have h5 : (cE I + bexp I + 1) * 4 ^ K I ≤ 4 ^ K I * 2 ^ (bexp I + Lsz I + 8) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hc
  have := cE3_pos I (K I)
  omega
theorem tt_small (I : BasicData) : tt I * (2 * Bq I) * bnd I (K I) ≤ 1 := by
  unfold tt bnd Bq; push_cast
  rw [show (2 : ℝ) * 2 ^ bexp I = 2 ^ (bexp I + 1) by ring, mul_assoc, ← pow_add, one_div, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact pow_le_pow_right₀ (by norm_num) (exp_bound I)
theorem tt_small' (I : BasicData) {k : ℕ} (hk : k ≤ K I) {Z : ℝ} (hZ : Z ≤ bnd I k) :
    tt I * Z ≤ 1 := by
  have h1 := tt_small I
  have h2 := bnd_mono I hk
  have h3 := one_le_Bq I
  have h4 := tt_pos I
  have h5 := one_le_bnd I k
  calc tt I * Z ≤ tt I * bnd I (K I) := mul_le_mul_of_nonneg_left (hZ.trans h2) h4.le
    _ ≤ tt I * (2 * Bq I) * bnd I (K I) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ h4.le
        have := one_le_bnd I (K I); nlinarith
    _ ≤ 1 := h1
theorem parts_bound (I : BasicInst) (y : Fin I.1.circ.n → ℝ) (hy : y ∈ I.1.dom) :
    ∀ k < I.1.circ.n + I.1.circ.ops.length, InB4 (bnd I.1 k) (pt I.1 y k) := by
  have hw := I.2.wellFormed
  have hB := (box_bound I).1 y hy
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  by_cases hkn : k < I.1.circ.n
  · rw [pt_input _ _ _ hkn]
    have h0 := B_le_bnd0 I.1
    have h1 := bnd_mono I.1 (Nat.zero_le k)
    have hyk := abs_le.1 (hB ⟨k, hkn⟩)
    have := Bq_pos I.1
    have := one_le_bnd I.1 k
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [Nf, Mf] <;> linarith
  · obtain ⟨idx, rfl⟩ : ∃ idx, k = I.1.circ.n + idx := ⟨k - I.1.circ.n, by omega⟩
    have hidx : idx < I.1.circ.ops.length := by omega
    rw [pt_op _ _ hw idx hidx]
    have hr := hw.1 idx hidx
    have hmem : I.1.circ.ops[idx] ∈ I.1.circ.ops := List.getElem_mem hidx
    generalize I.1.circ.ops[idx] = op at hr hmem
    set X := bnd I.1 (I.1.circ.n + idx - 1) with hX
    have hX1 : 1 ≤ X := one_le_bnd _ _
    have hXk' : 0 < I.1.circ.n + idx → 4 * X ^ 3 ≤ bnd I.1 (I.1.circ.n + idx) := by
      intro hpos
      have := bnd_step I.1 (I.1.circ.n + idx - 1)
      rwa [show I.1.circ.n + idx - 1 + 1 = I.1.circ.n + idx by omega] at this
    have hX2 : 4 * X ^ 2 ≤ 4 * X ^ 3 := by nlinarith
    have hX3 : 2 * X * X ≤ 4 * X ^ 3 := by nlinarith
    have hop : ∀ i, i < I.1.circ.n + idx → InB4 X (pt I.1 y i) := by
      intro i hi
      obtain ⟨h1, h2⟩ := ih i hi (by omega)
      have := bnd_mono I.1 (show i ≤ I.1.circ.n + idx - 1 by omega)
      exact ⟨h1.mono this, h2.mono this⟩
    cases op with
    | const q =>
      have hq := abs_le.1 (const_bound I.1 q hmem)
      have h0 := L_le_bnd0 I.1
      have h1 := bnd_mono I.1 (Nat.zero_le (I.1.circ.n + idx))
      have h2 := one_le_bnd I.1 (I.1.circ.n + idx)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [pstep, Nf, Mf] <;> push_cast <;>
        first | positivity | (simp only [max_le_iff]; constructor <;> linarith) | linarith
    | add i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · exact (add_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)).mono (by linarith)
      · exact (sprod_inB hMi hMj).mono (by linarith)
    | sub i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · exact (addx_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)).mono (by linarith)
      · exact (sprod_inB hMi hMj).mono (by linarith)
    | mul i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · exact (sprod_inB hNi hNj).mono (by linarith)
      · exact (sprod_inB hMi hMj).mono (by linarith)
    | div i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · exact (sprod_inB (sprod_inB hNi hMj) hNj).mono (by nlinarith)
      · exact (sprod_inB (sprod_inB hMi hNj) hNj).mono (by nlinarith)
    | max i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · have h1 := addx_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)
        have h2 := addx_inB (sprod_inB hNj hMi) (sprod_inB hNi hMj)
        obtain ⟨a1, a1', a2, a2'⟩ := h1
        obtain ⟨b1, b1', b2, b2'⟩ := h2
        obtain ⟨_, _, c2, c2'⟩ := add_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)
        simp only at a1 a1' a2 a2' b1 b1' b2 b2' c2 c2'
        simp only [InB]
        refine ⟨le_max_of_le_left a1, max_le (by linarith) (by linarith), c2, by linarith⟩
      · exact (sprod_inB hMi hMj).mono (by linarith)
    | min i j =>
      simp only [AlgOp.ReadsBelow] at hr
      have hXk := hXk' (by omega)
      obtain ⟨hNi, hMi⟩ := hop i hr.1
      obtain ⟨hNj, hMj⟩ := hop j hr.2
      simp only [pt] at hNi hMi hNj hMj
      simp only [pstep]
      refine ⟨?_, ?_⟩ <;> simp only [Nf_mk, Mf_mk]
      · have h1 := addx_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)
        have h2 := addx_inB (sprod_inB hNj hMi) (sprod_inB hNi hMj)
        obtain ⟨a1, a1', a2, a2'⟩ := h1
        obtain ⟨b1, b1', b2, b2'⟩ := h2
        obtain ⟨_, _, c2, c2'⟩ := add_inB (sprod_inB hNi hMj) (sprod_inB hNj hMi)
        simp only at a1 a1' a2 a2' b1 b1' b2 b2' c2 c2'
        simp only [InB]
        refine ⟨le_min a1 b1, (min_le_left _ _).trans (by linarith), c2, by linarith⟩
      · exact (sprod_inB hMi hMj).mono (by linarith)
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_B


