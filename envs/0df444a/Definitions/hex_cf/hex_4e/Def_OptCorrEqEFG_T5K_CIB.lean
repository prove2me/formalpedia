-- Prove2me | Definitions.hex_cf.hex_4e.Def_OptCorrEqEFG_T5K_CIB
-- name    : OptCorrEqEFG_T5K_CIB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:15.717236+00:00
-- url     : https://prove2.me/theorems/cf4e6c6d-aa03-5adb-934b-c75bb50f7615
-- title:
--   Theorem 5 proof library: gadgets evaluate the circuit
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the gadget lemmas (clamp, products, sums, division, max/min), the squaring chain for the global scale, and the theorem that the output players hold the circuit's value.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_e9.hex_73.Def_OptCorrEqEFG_T5K_CIA
section PK_Sol5_CIRC_G
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal
@[simp] theorem evalPoly_nil (q : ℕ → ℝ) : evalPoly q [] = 0 := by simp [evalPoly]
@[simp] theorem evalPoly_cons (q : ℕ → ℝ) (m : ℚ × List ℕ) (A : Poly) :
    evalPoly q (m :: A) = (m.1 : ℝ) * (m.2.map q).prod + evalPoly q A := by
  simp [evalPoly]
theorem div_gadget {q : ℕ → ℝ} {g : Gadget} (hg : GRel q g) {t : ℝ} (ht : 0 < t) (hB : evalPoly q g.B = t)
    (h0 : 0 ≤ evalPoly q g.A) (h1 : evalPoly q g.A ≤ t) : q g.v = evalPoly q g.A / t := by
  unfold GRel at hg; rw [hB] at hg
  rcases hg with hg | ⟨_, hA⟩ | ⟨_, hA⟩
  · rw [← hg]; field_simp
  · linarith
  · linarith
section
variable {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1)
include h01
theorem aff_clamp {v : ℕ} {A : Poly} (hg : GRel q (aff v A)) :
    q v = min 1 (max 0 (evalPoly q A)) := by
  have h := h01 v
  simp only [GRel, aff, evalPoly_cons, evalPoly_nil, List.map_nil, List.prod_nil] at hg
  push_cast at hg
  rcases hg with hg | ⟨hv, hA⟩ | ⟨hv, hA⟩
  · simp only [mul_one, add_zero] at hg
    rw [← hg, max_eq_right h.1, min_eq_right h.2]
  · rw [hv, min_eq_left]; simp only [mul_one, add_zero] at hA; exact le_max_of_le_right hA.le
  · rw [hv, max_eq_left hA.le, min_eq_right (by norm_num)]
theorem aff_exact {v : ℕ} {A : Poly} (hg : GRel q (aff v A)) (h0 : 0 ≤ evalPoly q A)
    (h1 : evalPoly q A ≤ 1) : q v = evalPoly q A := by
  rw [aff_clamp h01 hg, max_eq_right h0, min_eq_right h1]
end
def Sc (q : ℕ → ℝ) (t : ℝ) (pp pn : ℕ) (a : ℝ × ℝ) : Prop := q pp = t * a.1 ∧ q pn = t * a.2
def ScP (q : ℕ → ℝ) (t : ℝ) (a b c d : ℕ) (p : P4) : Prop := Sc q t a b (Nf p) ∧ Sc q t c d (Mf p)
section
variable {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1)
include h01
theorem prodG_ok {t X Y : ℝ} (ht : 0 < t) {tw vp vn c1 c2 Pp Pn Qp Qn : ℕ}
    (hg : ∀ g ∈ prodG tw vp vn c1 c2 Pp Pn Qp Qn, GRel q g) (htw : q tw = t) {a b : ℝ × ℝ}
    (hP : Sc q t Pp Pn a) (hQ : Sc q t Qp Qn b) (ha : InB X a) (hb : InB Y b)
    (hs : t * (2 * X * Y) ≤ 1) : Sc q t vp vn (sprod a b) := by
  simp only [prodG, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have hc1 : q c1 = q Qp := by
    rw [aff_exact h01 g1] <;> simp [(h01 Qp).1, (h01 Qp).2]
  have hc2 : q c2 = q Qn := by
    rw [aff_exact h01 g2] <;> simp [(h01 Qn).1, (h01 Qn).2]
  have hsb := sprod_inB ha hb
  obtain ⟨s1, s1', s2, s2'⟩ := hsb
  obtain ⟨a1, -, a2, -⟩ := ha
  obtain ⟨b1, -, b2, -⟩ := hb
  have hBv : evalPoly q [(1, [tw])] = t := by simp [htw]
  have e1 : evalPoly q [(1, [Pp, c1]), (1, [Pn, c2])] = t * (t * (sprod a b).1) := by
    simp [hc1, hc2, hP.1, hP.2, hQ.1, hQ.2, sprod]; ring
  have e2 : evalPoly q [(1, [Pp, c2]), (1, [Pn, c1])] = t * (t * (sprod a b).2) := by
    simp [hc1, hc2, hP.1, hP.2, hQ.1, hQ.2, sprod]; ring
  have k1 : t * (sprod a b).1 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left s1' ht.le) hs
  have k2 : t * (sprod a b).2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left s2' ht.le) hs
  constructor
  · have := div_gadget g3 ht hBv (by rw [e1]; positivity) (by rw [e1]; nlinarith)
    simp only at this; rw [this, e1]; field_simp
  · have := div_gadget g4 ht hBv (by rw [e2]; positivity) (by rw [e2]; nlinarith)
    simp only at this; rw [this, e2]; field_simp
theorem sum_ok {t u w : ℝ} {v p1 p2 : ℕ} (hg : GRel q (aff v [(1, [p1]), (1, [p2])]))
    (h1 : q p1 = t * u) (h2 : q p2 = t * w) (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : t * (u + w) ≤ 1) : q v = t * (u + w) := by
  have e : evalPoly q [(1, [p1]), (1, [p2])] = t * (u + w) := by simp [h1, h2]; ring
  rw [aff_exact h01 hg (by rw [e]; positivity) (by rw [e]; exact hs), e]
theorem diff_ok {t u w : ℝ} {v p1 p2 : ℕ} (hg : GRel q (aff v [(1, [p1]), (-1, [p2])]))
    (h1 : q p1 = t * u) (h2 : q p2 = t * w) (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : t * u ≤ 1) : q v = t * max (u - w) 0 := by
  have e : evalPoly q [(1, [p1]), (-1, [p2])] = t * (u - w) := by simp [h1, h2]; ring
  rw [aff_clamp h01 hg, e]
  rcases le_total (u - w) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by nlinarith), min_eq_right (by norm_num)]; ring
  · rw [max_eq_left h, max_eq_right (by positivity), min_eq_right (by nlinarith)]
end
theorem max_alg (a b : ℝ) : a + max (b - a) 0 = max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring
theorem min_alg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max (a - max (a - b) 0) 0 = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith : a - b ≤ 0), min_eq_left h, sub_zero, max_eq_left ha]
  · rw [max_eq_left (by linarith : 0 ≤ a - b), min_eq_right h, sub_sub_cancel, max_eq_left hb]
theorem tchain (I : BasicData) {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1)
    (hg : ∀ g ∈ tGadgets I, GRel q g) : ∀ i ≤ Dexp I, q (Tv I i) = (1 / 2) ^ (2 ^ i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have := aff_exact h01 (hg _ (List.mem_cons_self ..)) (by norm_num) (by norm_num)
    rw [this]; norm_num
  | succ i ih =>
    intro hi
    have hm1 : aff (Cv I i) [(1, [Tv I i])] ∈ tGadgets I :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), by simp⟩)
    have hm2 : aff (Tv I (i + 1)) [(1, [Tv I i, Cv I i])] ∈ tGadgets I :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), by simp⟩)
    have hTi := ih (by omega)
    have hC : q (Cv I i) = q (Tv I i) := by
      rw [aff_exact h01 (hg _ hm1)] <;> simp [(h01 (Tv I i)).1, (h01 (Tv I i)).2]
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ (2 ^ i) := by positivity
    have hle : ((1 : ℝ) / 2) ^ (2 ^ i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [aff_exact h01 (hg _ hm2)] <;> simp only [evalPoly_cons, evalPoly_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, hC, hTi] <;> push_cast
    · rw [pow_succ, pow_mul]; ring
    · positivity
    · nlinarith
theorem tw_eq (I : BasicData) {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1)
    (hg : ∀ g ∈ tGadgets I, GRel q g) : q (tw I) = tt I :=
  tchain I h01 hg (Dexp I) le_rfl
theorem mem_all_t (I : BasicData) {g : Gadget} (h : g ∈ tGadgets I) : g ∈ allGadgets I := by
  unfold allGadgets; simp [h]
theorem mem_all_w (I : BasicData) {k : ℕ} (hk : k < K I) {g : Gadget} (h : g ∈ wireGadgets I k) :
    g ∈ allGadgets I := by
  unfold allGadgets
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, h⟩)
theorem mem_all_o (I : BasicData) {g : Gadget} (h : g ∈ outGadgets I) : g ∈ allGadgets I := by
  unfold allGadgets; simp [h]
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_G

section PK_Sol5_CIRC_O
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal
theorem bnd_sum {t X u w : ℝ} (ht : 0 ≤ t) (hu : u ≤ 2 * X * X) (hw : w ≤ 2 * X * X)
    (hs : t * (4 * X ^ 3) ≤ 1) (hX : 1 ≤ X) : t * (u + w) ≤ 1 := by
  have h3 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX (by norm_num)
  have h4 : u + w ≤ 4 * X ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 ht]
theorem bnd_two {t X : ℝ} (ht : 0 ≤ t) (hs : t * (4 * X ^ 3) ≤ 1) (hX : 1 ≤ X) :
    t * (2 * X * X) ≤ 1 := by
  have h3 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX (by norm_num)
  have h4 : 2 * X * X ≤ 4 * X ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 ht]
section
variable {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1) {t X : ℝ} (ht : 0 < t) (hX1 : 1 ≤ X)
  (hs : t * (4 * X ^ 3) ≤ 1) {tw0 : ℕ} (htw : q tw0 = t) (w : List P4) {i j : ℕ}
  {Npi Nni Mpi Mni Npj Nnj Mpj Mnj : ℕ}
  (hi : ScP q t Npi Nni Mpi Mni (w.getD i 0)) (hj : ScP q t Npj Nnj Mpj Mnj (w.getD j 0))
  (hbi : InB4 X (w.getD i 0)) (hbj : InB4 X (w.getD j 0)) {b Npk Nnk Mpk Mnk : ℕ}
include h01 ht hX1 hs htw hi hj hbi hbj
theorem add_step
    (hg : ∀ g ∈ prodG tw0 (b + 8) (b + 10) (b + 12) (b + 14) Npi Nni Mpj Mnj ++
      prodG tw0 (b + 16) (b + 18) (b + 20) (b + 22) Npj Nnj Mpi Mni ++
      [aff Npk [(1, [b + 8]), (1, [b + 16])], aff Nnk [(1, [b + 10]), (1, [b + 18])]] ++
      prodG tw0 Mpk Mnk (b + 24) (b + 26) Mpi Mni Mpj Mnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.add i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have hU := prodG_ok h01 ht (vp := b + 8) (vn := b + 10) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.1 hj.2 hbi.1 hbj.2 h2
  have hV := prodG_ok h01 ht (vp := b + 16) (vn := b + 18) (c1 := b + 20) (c2 := b + 22) (fun g h => hg g (by simp [h])) htw hj.1 hi.2 hbj.1 hbi.2 h2
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 24) (c2 := b + 26) (fun g h => hg g (by simp [h])) htw hi.2 hj.2 hbi.2 hbj.2 h2
  obtain ⟨u1, u1', u2, u2'⟩ := sprod_inB hbi.1 hbj.2
  obtain ⟨v1, v1', v2, v2'⟩ := sprod_inB hbj.1 hbi.2
  have hN1 := sum_ok h01 (v := Npk) (hg _ (by simp)) hU.1 hV.1 ht.le u1 v1 (bnd_sum ht.le u1' v1' hs hX1)
  have hN2 := sum_ok h01 (v := Nnk) (hg _ (by simp)) hU.2 hV.2 ht.le u2 v2 (bnd_sum ht.le u2' v2' hs hX1)
  exact ⟨⟨hN1, hN2⟩, hM⟩
theorem sub_step
    (hg : ∀ g ∈ prodG tw0 (b + 8) (b + 10) (b + 12) (b + 14) Npi Nni Mpj Mnj ++
      prodG tw0 (b + 16) (b + 18) (b + 20) (b + 22) Npj Nnj Mpi Mni ++
      [aff Npk [(1, [b + 8]), (1, [b + 18])], aff Nnk [(1, [b + 10]), (1, [b + 16])]] ++
      prodG tw0 Mpk Mnk (b + 24) (b + 26) Mpi Mni Mpj Mnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.sub i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have hU := prodG_ok h01 ht (vp := b + 8) (vn := b + 10) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.1 hj.2 hbi.1 hbj.2 h2
  have hV := prodG_ok h01 ht (vp := b + 16) (vn := b + 18) (c1 := b + 20) (c2 := b + 22) (fun g h => hg g (by simp [h])) htw hj.1 hi.2 hbj.1 hbi.2 h2
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 24) (c2 := b + 26) (fun g h => hg g (by simp [h])) htw hi.2 hj.2 hbi.2 hbj.2 h2
  obtain ⟨u1, u1', u2, u2'⟩ := sprod_inB hbi.1 hbj.2
  obtain ⟨v1, v1', v2, v2'⟩ := sprod_inB hbj.1 hbi.2
  have hN1 := sum_ok h01 (v := Npk) (hg _ (by simp)) hU.1 hV.2 ht.le u1 v2 (bnd_sum ht.le u1' v2' hs hX1)
  have hN2 := sum_ok h01 (v := Nnk) (hg _ (by simp)) hU.2 hV.1 ht.le u2 v1 (bnd_sum ht.le u2' v1' hs hX1)
  exact ⟨⟨hN1, hN2⟩, hM⟩
theorem mul_step
    (hg : ∀ g ∈ prodG tw0 Npk Nnk (b + 8) (b + 10) Npi Nni Npj Nnj ++
      prodG tw0 Mpk Mnk (b + 12) (b + 14) Mpi Mni Mpj Mnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.mul i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have hN := prodG_ok h01 ht (vp := Npk) (vn := Nnk) (c1 := b + 8) (c2 := b + 10) (fun g h => hg g (by simp [h])) htw hi.1 hj.1 hbi.1 hbj.1 h2
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.2 hj.2 hbi.2 hbj.2 h2
  exact ⟨hN, hM⟩
theorem div_step
    (hg : ∀ g ∈ prodG tw0 (b + 8) (b + 10) (b + 12) (b + 14) Npi Nni Mpj Mnj ++
      prodG tw0 Npk Nnk (b + 16) (b + 18) (b + 8) (b + 10) Npj Nnj ++
      prodG tw0 (b + 20) (b + 22) (b + 24) (b + 26) Mpi Mni Npj Nnj ++
      prodG tw0 Mpk Mnk (b + 28) (b + 30) (b + 20) (b + 22) Npj Nnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.div i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have h3 : t * (2 * (2 * X * X) * X) ≤ 1 := by
    have : 2 * (2 * X * X) * X = 4 * X ^ 3 := by ring
    rw [this]; exact hs
  have hU := prodG_ok h01 ht (vp := b + 8) (vn := b + 10) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.1 hj.2 hbi.1 hbj.2 h2
  have hW := prodG_ok h01 ht (vp := b + 20) (vn := b + 22) (c1 := b + 24) (c2 := b + 26) (fun g h => hg g (by simp [h])) htw hi.2 hj.1 hbi.2 hbj.1 h2
  have hN := prodG_ok h01 ht (vp := Npk) (vn := Nnk) (c1 := b + 16) (c2 := b + 18) (fun g h => hg g (by simp [h])) htw hU hj.1
    (sprod_inB hbi.1 hbj.2) hbj.1 h3
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 28) (c2 := b + 30) (fun g h => hg g (by simp [h])) htw hW hj.1
    (sprod_inB hbi.2 hbj.1) hbj.1 h3
  exact ⟨hN, hM⟩
theorem max_step
    (hg : ∀ g ∈ prodG tw0 (b + 8) (b + 10) (b + 12) (b + 14) Npi Nni Mpj Mnj ++
      prodG tw0 (b + 16) (b + 18) (b + 20) (b + 22) Npj Nnj Mpi Mni ++
      [aff (b + 24) [(1, [b + 8]), (1, [b + 18])], aff (b + 26) [(1, [b + 16]), (1, [b + 10])],
       aff (b + 28) [(1, [b + 26]), (-1, [b + 24])],
       aff Npk [(1, [b + 24]), (1, [b + 28])], aff Nnk [(1, [b + 10]), (1, [b + 18])]] ++
      prodG tw0 Mpk Mnk (b + 30) (b + 32) Mpi Mni Mpj Mnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.max i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have hU := prodG_ok h01 ht (vp := b + 8) (vn := b + 10) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.1 hj.2 hbi.1 hbj.2 h2
  have hV := prodG_ok h01 ht (vp := b + 16) (vn := b + 18) (c1 := b + 20) (c2 := b + 22) (fun g h => hg g (by simp [h])) htw hj.1 hi.2 hbj.1 hbi.2 h2
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 30) (c2 := b + 32) (fun g h => hg g (by simp [h])) htw hi.2 hj.2 hbi.2 hbj.2 h2
  obtain ⟨u1, u1', u2, u2'⟩ := sprod_inB hbi.1 hbj.2
  obtain ⟨v1, v1', v2, v2'⟩ := sprod_inB hbj.1 hbi.2
  have hA := sum_ok h01 (v := b + 24) (hg _ (by simp)) hU.1 hV.2 ht.le u1 v2 (bnd_sum ht.le u1' v2' hs hX1)
  have hB := sum_ok h01 (v := b + 26) (hg _ (by simp)) hV.1 hU.2 ht.le v1 u2 (bnd_sum ht.le v1' u2' hs hX1)
  have hD := diff_ok h01 (v := b + 28) (hg _ (by simp)) hB hA ht.le (by positivity) (by positivity)
    (bnd_sum ht.le v1' u2' hs hX1)
  have hsA := bnd_sum ht.le u1' v2' hs hX1
  have hsB := bnd_sum ht.le v1' u2' hs hX1
  have hN1 := sum_ok h01 (v := Npk) (hg _ (by simp)) hA hD ht.le (by positivity) (le_max_right _ _)
    (by rw [max_alg, mul_max_of_nonneg _ _ ht.le]; exact max_le hsA hsB)
  have hN2 := sum_ok h01 (v := Nnk) (hg _ (by simp)) hU.2 hV.2 ht.le u2 v2 (bnd_sum ht.le u2' v2' hs hX1)
  refine ⟨⟨?_, hN2⟩, hM⟩
  rw [hN1, max_alg]; rfl
theorem min_step
    (hg : ∀ g ∈ prodG tw0 (b + 8) (b + 10) (b + 12) (b + 14) Npi Nni Mpj Mnj ++
      prodG tw0 (b + 16) (b + 18) (b + 20) (b + 22) Npj Nnj Mpi Mni ++
      [aff (b + 24) [(1, [b + 8]), (1, [b + 18])], aff (b + 26) [(1, [b + 16]), (1, [b + 10])],
       aff (b + 28) [(1, [b + 24]), (-1, [b + 26])],
       aff Npk [(1, [b + 24]), (-1, [b + 28])], aff Nnk [(1, [b + 10]), (1, [b + 18])]] ++
      prodG tw0 Mpk Mnk (b + 30) (b + 32) Mpi Mni Mpj Mnj, GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.min i j)) := by
  have h2 := bnd_two ht.le hs hX1
  have hU := prodG_ok h01 ht (vp := b + 8) (vn := b + 10) (c1 := b + 12) (c2 := b + 14) (fun g h => hg g (by simp [h])) htw hi.1 hj.2 hbi.1 hbj.2 h2
  have hV := prodG_ok h01 ht (vp := b + 16) (vn := b + 18) (c1 := b + 20) (c2 := b + 22) (fun g h => hg g (by simp [h])) htw hj.1 hi.2 hbj.1 hbi.2 h2
  have hM := prodG_ok h01 ht (vp := Mpk) (vn := Mnk) (c1 := b + 30) (c2 := b + 32) (fun g h => hg g (by simp [h])) htw hi.2 hj.2 hbi.2 hbj.2 h2
  obtain ⟨u1, u1', u2, u2'⟩ := sprod_inB hbi.1 hbj.2
  obtain ⟨v1, v1', v2, v2'⟩ := sprod_inB hbj.1 hbi.2
  have hsA := bnd_sum ht.le u1' v2' hs hX1
  have hA := sum_ok h01 (v := b + 24) (hg _ (by simp)) hU.1 hV.2 ht.le u1 v2 hsA
  have hB := sum_ok h01 (v := b + 26) (hg _ (by simp)) hV.1 hU.2 ht.le v1 u2 (bnd_sum ht.le v1' u2' hs hX1)
  have hD := diff_ok h01 (v := b + 28) (hg _ (by simp)) hA hB ht.le (by positivity) (by positivity) hsA
  have hN1 := diff_ok h01 (v := Npk) (hg _ (by simp)) hA hD ht.le (by positivity) (le_max_right _ _) hsA
  have hN2 := sum_ok h01 (v := Nnk) (hg _ (by simp)) hU.2 hV.2 ht.le u2 v2 (bnd_sum ht.le u2' v2' hs hX1)
  refine ⟨⟨?_, hN2⟩, hM⟩
  rw [hN1, min_alg _ _ (by positivity) (by positivity)]; rfl
end
theorem const_step {q : ℕ → ℝ} (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1) {t : ℝ} (ht : 0 < t)
    {tw0 : ℕ} (htw : q tw0 = t) (w : List P4) (c : ℚ) (hc : t * |(c : ℝ)| ≤ 1) (ht1 : t ≤ 1)
    {Npk Nnk Mpk Mnk : ℕ}
    (hg : ∀ g ∈ [aff Npk [(max c 0, [tw0])], aff Nnk [(max (-c) 0, [tw0])],
       aff Mpk [(1, [tw0])], aff Mnk []], GRel q g) :
    ScP q t Npk Nnk Mpk Mnk (pstep w (AlgOp.const c)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have hm1 : ((max c 0 : ℚ) : ℝ) ≤ |(c : ℝ)| := by
    push_cast; exact max_le (le_abs_self _) (abs_nonneg _)
  have hm2 : ((max (-c) 0 : ℚ) : ℝ) ≤ |(c : ℝ)| := by
    push_cast; exact max_le (neg_le_abs _) (abs_nonneg _)
  have p1 : (0 : ℝ) ≤ ((max c 0 : ℚ) : ℝ) := by exact_mod_cast le_max_right _ _
  have p2 : (0 : ℝ) ≤ ((max (-c) 0 : ℚ) : ℝ) := by exact_mod_cast le_max_right _ _
  have e1 : evalPoly q [(max c 0, [tw0])] = t * ((max c 0 : ℚ) : ℝ) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, htw]; ring
  have e2 : evalPoly q [(max (-c) 0, [tw0])] = t * ((max (-c) 0 : ℚ) : ℝ) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, htw]; ring
  have e3 : evalPoly q [(1, [tw0])] = t := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, htw]; push_cast; ring
  have k1 := mul_le_mul_of_nonneg_left hm1 ht.le
  have k2 := mul_le_mul_of_nonneg_left hm2 ht.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [aff_exact h01 g1 (by rw [e1]; positivity) (by rw [e1]; linarith), e1]; rfl
  · rw [aff_exact h01 g2 (by rw [e2]; positivity) (by rw [e2]; linarith), e2]; rfl
  · rw [aff_exact h01 g3 (by rw [e3]; exact ht.le) (by rw [e3]; exact ht1), e3]
    simp [pstep, Mf]
  · rw [aff_exact h01 g4 (by simp) (by simp)]
    simp [pstep, Mf]
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_O

section PK_Sol5_CIRC_E
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.Circ
open FixpReciprocal
theorem kap_pos (I : BasicData) : (0 : ℝ) < kap I := by
  unfold kap Rq Lam Bq; push_cast; positivity
theorem wires_exact (I : BasicInst) (y : Fin I.1.circ.n → ℝ) (hy : y ∈ I.1.dom)
    (q : ℕ → ℝ) (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1) (hg : ∀ g ∈ allGadgets I.1, GRel q g)
    (hY : ∀ j : Fin I.1.circ.n, q (Yv I.1 j) = kap I.1 * (y j + Bq I.1 + Rq I.1)) :
    ∀ k < K I.1, ScP q (tt I.1) (Np I.1 k) (Nn I.1 k) (Mp I.1 k) (Mn I.1 k) (pt I.1 y k) := by
  have hw := I.2.wellFormed
  have htw := tw_eq I.1 h01 (fun g h => hg g (mem_all_t _ h))
  have ht := tt_pos I.1
  have hbd := parts_bound I y hy
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hgk : ∀ g ∈ wireGadgets I.1 k, GRel q g := fun g h => hg g (mem_all_w _ hk h)
  have hK : k < I.1.circ.n + I.1.circ.ops.length := hk
  by_cases hkn : k < I.1.circ.n
  · simp only [wireGadgets, if_pos (show k < nI I.1 from hkn), List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hgk
    obtain ⟨g1, g2, g3, g4⟩ := hgk
    rw [pt_input _ _ _ hkn]
    have hyk := abs_le.1 ((box_bound I).1 y hy ⟨k, hkn⟩)
    have hYk : q (Yv I.1 k) = kap I.1 * (y ⟨k, hkn⟩ + Bq I.1 + Rq I.1) := hY ⟨k, hkn⟩
    have hB2 : tt I.1 * (2 * Bq I.1) ≤ 1 := tt_small' I.1 (Nat.zero_le _) (B_le_bnd0 I.1)
    have hB0 := Bq_pos I.1
    have hk0 := kap_pos I.1
    have e1 : evalPoly q [(1 / kap I.1, [tw I.1, Yv I.1 k]), (-(Rq I.1), [tw I.1])] =
        tt I.1 * (y ⟨k, hkn⟩ + Bq I.1) := by
      simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, htw, hYk]
      push_cast
      field_simp
      ring
    have e2 : evalPoly q [(Bq I.1, [tw I.1])] = tt I.1 * Bq I.1 := by
      simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, htw]; ring
    have e3 : evalPoly q [(1, [tw I.1])] = tt I.1 := by
      simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, htw]; push_cast; ring
    have m1 : tt I.1 * (y ⟨k, hkn⟩ + Bq I.1) ≤ tt I.1 * (2 * Bq I.1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    have m2 : tt I.1 * Bq I.1 ≤ tt I.1 * (2 * Bq I.1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    have m3 : 0 ≤ tt I.1 * (y ⟨k, hkn⟩ + Bq I.1) := mul_nonneg ht.le (by linarith)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [aff_exact h01 g1 (by rw [e1]; exact m3) (by rw [e1]; linarith), e1]; rfl
    · rw [aff_exact h01 g2 (by rw [e2]; exact mul_nonneg ht.le hB0.le) (by rw [e2]; linarith), e2]
      rfl
    · rw [aff_exact h01 g3 (by rw [e3]; exact ht.le) (by rw [e3]; exact tt_le_one _), e3]
      show tt I.1 = tt I.1 * 1
      rw [mul_one]
    · rw [aff_exact h01 g4 (by rw [evalPoly_nil]) (by rw [evalPoly_nil]; norm_num), evalPoly_nil]
      show (0 : ℝ) = tt I.1 * 0
      rw [mul_zero]
  · obtain ⟨idx, rfl⟩ : ∃ idx, k = I.1.circ.n + idx := ⟨k - I.1.circ.n, by omega⟩
    have hidx : idx < I.1.circ.ops.length := by omega
    have hget : I.1.circ.ops.getD (I.1.circ.n + idx - nI I.1) (AlgOp.const 0) =
        I.1.circ.ops[idx] := by
      simp [nI, List.getD_eq_getElem?_getD, hidx]
    simp only [wireGadgets, if_neg (show ¬ (I.1.circ.n + idx < nI I.1) by simp [nI]),
      hget] at hgk
    rw [pt_op _ _ hw idx hidx]
    have hr := hw.1 idx hidx
    have hmem : I.1.circ.ops[idx] ∈ I.1.circ.ops := List.getElem_mem hidx
    generalize I.1.circ.ops[idx] = op at hr hmem hgk ⊢
    set X := bnd I.1 (I.1.circ.n + idx - 1) with hX
    have hX1 : 1 ≤ X := one_le_bnd _ _
    have hKk : I.1.circ.n + idx ≤ K I.1 := hk.le
    have hs' : 0 < I.1.circ.n + idx → tt I.1 * (4 * X ^ 3) ≤ 1 := by
      intro hpos
      have := bnd_step I.1 (I.1.circ.n + idx - 1)
      rw [show I.1.circ.n + idx - 1 + 1 = I.1.circ.n + idx by omega] at this
      exact tt_small' I.1 hKk this
    have hop : ∀ i, i < I.1.circ.n + idx →
        ScP q (tt I.1) (Np I.1 i) (Nn I.1 i) (Mp I.1 i) (Mn I.1 i) ((parts I.1 y).getD i 0) ∧
        InB4 X ((parts I.1 y).getD i 0) := by
      intro i hi
      refine ⟨ih i hi (by unfold K; omega), ?_⟩
      obtain ⟨h1, h2⟩ := hbd i (by omega)
      have := bnd_mono I.1 (show i ≤ I.1.circ.n + idx - 1 by omega)
      exact ⟨h1.mono this, h2.mono this⟩
    cases op with
    | const c =>
      have hc := const_bound I.1 c hmem
      have hc' : tt I.1 * |(c : ℝ)| ≤ 1 :=
        tt_small' I.1 (Nat.zero_le _) (hc.trans (L_le_bnd0 I.1))
      exact const_step h01 ht htw _ c hc' (tt_le_one _) hgk
    | add i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact add_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
    | sub i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact sub_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
    | mul i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact mul_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
    | div i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact div_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
    | max i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact max_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
    | min i j =>
      simp only [AlgOp.ReadsBelow] at hr
      obtain ⟨hi, hbi⟩ := hop i hr.1
      obtain ⟨hj, hbj⟩ := hop j hr.2
      exact min_step h01 ht hX1 (hs' (by omega)) htw _ hi hj hbi hbj hgk
end OptCorrEqEFG.T5H.Circ

end PK_Sol5_CIRC_E

section PK_Sol5_CIRC
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
open FixpReciprocal Circ
theorem circ_eval (I : BasicInst) (y : Fin I.1.circ.n → ℝ) (hy : y ∈ I.1.dom)
    (q : ℕ → ℝ) (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1) (hg : ∀ g ∈ allGadgets I.1, GRel q g)
    (hY : ∀ j : Fin I.1.circ.n, q (Yv I.1 j) = kap I.1 * (y j + Bq I.1 + Rq I.1)) :
    ∀ j : Fin I.1.circ.n, q (Xv j) = (I.1.circ.evalOut y j + Bq I.1) / (2 * Bq I.1) := by
  intro j
  have hw := I.2.wellFormed
  have hjl : (j : ℕ) < I.1.circ.out.length := by rw [hw.2.1]; exact j.2
  have hoeq : I.1.circ.out.getD j 0 = I.1.circ.out[(j : ℕ)] := List.getD_eq_getElem _ _ hjl
  have homem : I.1.circ.out.getD j 0 ∈ I.1.circ.out := hoeq ▸ List.getElem_mem hjl
  have hoK : I.1.circ.out.getD j 0 < K I.1 := hw.2.2 _ homem
  have hF := (box_bound I).1 _ (I.2.mapsTo hy) j
  have hFe : I.1.circ.evalOut y j = (I.1.circ.wires y).getD (I.1.circ.out.getD j 0) 0 := rfl
  have hmo : ∀ g ∈ outGadgets I.1, GRel q g := fun g h => hg g (mem_all_o _ h)
  have hmj : ∀ g ∈ [aff (numV I.1 j) [(1, [Np I.1 (I.1.circ.out.getD j 0)]),
        (Bq I.1, [Mp I.1 (I.1.circ.out.getD j 0)]), (-1, [Nn I.1 (I.1.circ.out.getD j 0)]),
        (-(Bq I.1), [Mn I.1 (I.1.circ.out.getD j 0)])],
      aff (denV I.1 j) [(2 * Bq I.1, [Mp I.1 (I.1.circ.out.getD j 0)]),
        (-(2 * Bq I.1), [Mn I.1 (I.1.circ.out.getD j 0)])],
      (⟨Xv j, nI I.1 + j, [(1, [numV I.1 j])], [(1, [denV I.1 j])]⟩ : Gadget)], GRel q g :=
    fun g h => hmo g (List.mem_flatMap.2 ⟨j, List.mem_range.2 j.2, h⟩)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hmj
  obtain ⟨gN, gD, gX⟩ := hmj
  generalize I.1.circ.out.getD j 0 = o at hoK hFe gN gD gX
  have hex := wires_exact I y hy q h01 hg hY o hoK
  obtain ⟨hMpos, hwo⟩ := parts_sem I y hy o hoK
  obtain ⟨⟨n1, n1', n2, n2'⟩, ⟨m1, m1', m2, m2'⟩⟩ := parts_bound I y hy o hoK
  obtain ⟨⟨eN1, eN2⟩, ⟨eM1, eM2⟩⟩ := hex
  rw [hFe, hwo] at hF ⊢
  set p := pt I.1 y o
  set t := tt I.1 with ht_def
  have ht := tt_pos I.1
  have hB0 := Bq_pos I.1
  have hB1 := one_le_Bq I.1
  set B : ℝ := (Bq I.1 : ℝ) with hB_def
  set N := sv (Nf p) with hN
  set M := sv (Mf p) with hM
  have hNM := abs_le.1 hF
  rw [div_le_iff₀ hMpos] at hNM
  have hNM1 := hNM.1
  rw [le_div_iff₀ hMpos] at hNM1
  have hNM2 := hNM.2
  have eNum : evalPoly q [(1, [Np I.1 o]), (Bq I.1, [Mp I.1 o]), (-1, [Nn I.1 o]),
      (-(Bq I.1), [Mn I.1 o])] = t * (N + B * M) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, eN1, eN2, eM1, eM2, hN, hM, sv]
    push_cast; ring
  have eDen : evalPoly q [(2 * Bq I.1, [Mp I.1 o]), (-(2 * Bq I.1), [Mn I.1 o])] =
      t * (2 * B * M) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, eM1, eM2, hM, sv]
    push_cast; ring
  set G := bnd I.1 (K I.1)
  have hG := bnd_mono I.1 hoK.le
  have hsm := tt_small I.1
  have hNle : N ≤ G := by simp only [hN, sv]; linarith
  have hMle : M ≤ G := by simp only [hM, sv]; linarith
  have hG0 : 0 ≤ G := le_trans zero_le_one (one_le_bnd _ _)
  have hBM : B * M ≤ B * G := mul_le_mul_of_nonneg_left hMle hB0.le
  have hGB : G ≤ B * G := le_mul_of_one_le_left hG0 hB1
  have hnum0 : 0 ≤ N + B * M := by nlinarith
  have hnum1 : N + B * M ≤ 2 * B * G := by nlinarith
  have hden1 : 2 * B * M ≤ 2 * B * G := by nlinarith
  have hsm' : t * (2 * B * G) ≤ 1 := by
    have : t * (2 * B * G) = t * (2 * B) * G := by ring
    rw [this]; exact hsm
  have qN : q (numV I.1 j) = t * (N + B * M) := by
    rw [aff_exact h01 gN (by rw [eNum]; exact mul_nonneg ht.le hnum0)
      (by rw [eNum]; exact (mul_le_mul_of_nonneg_left hnum1 ht.le).trans hsm'), eNum]
  have hden0 : 0 < t * (2 * B * M) := by
    have : 0 < 2 * B * M := by
      have := mul_pos hB0 hMpos; linarith
    exact mul_pos ht this
  have qD : q (denV I.1 j) = t * (2 * B * M) := by
    rw [aff_exact h01 gD (by rw [eDen]; exact hden0.le)
      (by rw [eDen]; exact (mul_le_mul_of_nonneg_left hden1 ht.le).trans hsm'), eDen]
  have eA : evalPoly q [(1, [numV I.1 j])] = t * (N + B * M) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, qN]; push_cast; ring
  have eB : evalPoly q [(1, [denV I.1 j])] = t * (2 * B * M) := by
    simp only [evalPoly_cons, evalPoly_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, qD]; push_cast; ring
  have hX := div_gadget gX hden0 eB (by rw [eA]; exact mul_nonneg ht.le hnum0)
    (by rw [eA]; exact mul_le_mul_of_nonneg_left (by linarith) ht.le)
  simp only at hX
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hM0 : M ≠ 0 := ne_of_gt hMpos
  have hB0' : B ≠ 0 := ne_of_gt hB0
  rw [hX, eA]
  field_simp
end OptCorrEqEFG.T5H

end PK_Sol5_CIRC


