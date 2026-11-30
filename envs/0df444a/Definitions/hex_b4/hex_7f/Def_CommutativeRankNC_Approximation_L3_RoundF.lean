-- Prove2me | Definitions.hex_b4.hex_7f.Def_CommutativeRankNC_Approximation_L3_RoundF
-- name    : CommutativeRankNC_Approximation_L3_RoundF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:46:36.211807+00:00
-- url     : https://prove2.me/theorems/b47ff81f-67d1-57ce-90ed-f5f081102267
-- title:
--   Boosting rounds as a circuit block (part 7): size bound theorem
-- statement:
--   The round component satisfies the polynomial size hypothesis of `BoundedBy`: every expression value occurring in its compiled array is below $(N+2)^c$ for an explicit $c$ depending only on $k$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_a1.hex_d8.Def_CommutativeRankNC_Approximation_L3_RoundE2
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
theorem LB_loop {N cI k : ℕ} {σ : List ℕ} {c : E} {b : Block} (h : LB N cI k σ b) :
    LB N cI k σ (.loop c b) := by
  intro q dims body hq
  simp only [leafAt] at hq
  exact h q dims body hq
theorem leafAtL_mem : ∀ (bs : List Block) (c : ℕ) (q : List ℕ) (r : List E × BBody),
    leafAtL bs c q = some r → ∃ b ∈ bs, leafAt b q = some r
  | [], _, _, _, h => by simp [leafAtL] at h
  | b :: bs, 0, q, r, h => ⟨b, by simp, by simpa [leafAtL] using h⟩
  | b :: bs, c + 1, q, r, h => by
    simp only [leafAtL] at h
    obtain ⟨b', hb', h'⟩ := leafAtL_mem bs c q r h
    exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
theorem LB_seq {N cI k : ℕ} {σ : List ℕ} {bs : List Block} (h : ∀ b ∈ bs, LB N cI k σ b) :
    LB N cI k σ (.seq bs) := by
  intro q dims body hq
  rcases q with _ | ⟨c, q⟩
  · simp [leafAt] at hq
  · simp only [leafAt] at hq
    obtain ⟨b, hb, h'⟩ := leafAtL_mem bs c q _ hq
    exact h b hb q dims body h'
section leaves
variable (k N cI : ℕ) (σ : List ℕ) (hk : 0 < k) (hg : ∀ j, σ.getD j 0 < Kd k N)
  (hσ : ∀ i ∈ σ, i < Kd k N)
include hg hk hσ in
theorem bk_LB : LB N cI k σ (bkBlk k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  obtain ⟨h3, h4⟩ := mxP_hNE k N σ hk
  obtain ⟨h5, h6⟩ := mxP_wE k N σ hk
  have h7 := mxP_hZ k N σ hk
  have h8 := pw_hNL k N hk
  have g3 := hg 3
  have e2 : 2 ^ (hNc N + 2 + Lc k N) = 2 * 2 ^ (hNc N + 1 + Lc k N) := by
    rw [show hNc N + 2 + Lc k N = (hNc N + 1 + Lc k N) + 1 by omega, pow_succ]; ring
  intro q dims body hq e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine Berk.berk_exprs_maxv_rb N (Bh k N cI) σ 4 .N hNE (lE k) (wE k) _ N (hNc N) (Lc k N)
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (fun _ => rfl) (fun _ => by rw [eval_hNE])
    (fun _ => by rw [eval_lE]) (by omega) (by omega) (by omega) (by simp only [E.maxv]; omega)
    (by omega) (by omega) (by omega) ?_ q dims body hq e he
  intro eu ev ep eb hu hv hp hb x hx
  have := CE.eval_le_maxv N ep σ
  simp only [rGR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (simp only [E.maxv, E.eval, max_lt_iff]; omega)
include hg hk hσ in
theorem root_LB {BI : E → E → E → E → E → BRef} {MO NO : E → BRef}
    (hMO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (MO a), e.maxv N σ ≤ Bm k N cI)
    (hNO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (NO a), e.maxv N σ ≤ Bm k N cI)
    (hBI : ∀ a b c d e : E, a.maxv N σ ≤ 16 * Kd k N → b.maxv N σ ≤ 16 * Kd k N →
      c.maxv N σ ≤ 16 * Kd k N → d.maxv N σ ≤ 16 * Kd k N → e.maxv N σ ≤ 16 * Kd k N →
      ∀ x ∈ BRef.exprs (BI a b c d e), x.maxv N σ ≤ Bh k N cI) :
    LB N cI k σ (roundRoot k BI MO NO) := by
  have tab : LB N cI k σ (tabBlk k MO NO) := by
    unfold tabBlk
    refine LB_seq ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h <;> subst h
    · exact LB_loop (LB_loop (LB_loop (LB_loop (LB_loop (LB_loop (fa_LB k N cI σ hk hg hMO))))))
    · exact LB_loop (LB_loop (LB_loop (rl_LB k N cI σ hk hg hMO hNO)))
  have rnd : LB N cI k σ (rndBlk k BI) := by
    unfold rndBlk
    refine LB_loop (LB_seq ?_)
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h <;> subst h
    · exact LB_loop (LB_loop (fb_LB k N cI σ hk hg))
    · exact LB_loop (LB_loop (cand_LB k N cI σ hk hg hσ))
    · exact LB_loop (LB_loop (LB_loop (zm_LB k N cI σ hk hg hσ hBI)))
    · exact LB_loop (LB_loop (LB_loop (gr_LB k N cI σ hk hg hσ)))
    · exact LB_loop (bk_LB k N cI σ hk hg hσ)
    · exact LB_loop (LB_loop (nz2_LB k N cI σ hk hg))
    · exact LB_loop (LB_loop (LB_loop (cmp_LB k N cI σ hk hg)))
    · exact LB_loop (sel_LB k N cI σ hk hg)
    · exact LB_loop (st_LB k N cI σ hk hg hσ)
  have fin : LB N cI k σ (.loop .N (.loop .N (finLeaf k BI))) :=
    LB_loop (LB_loop (fin_LB k N cI σ hk hg hσ hBI))
  unfold roundRoot
  refine LB_seq ?_
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h <;> subst h
  · exact tab
  · exact rnd
  · exact fin
end leaves
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
def DE (k N : ℕ) (b : Block) : Prop := ∀ e ∈ dimExprs b, e.maxv N [] < Kd k N
theorem DE_leaf {k N : ℕ} {d : List E} {body : BBody} (h : ∀ e ∈ d, e.maxv N [] < Kd k N) :
    DE k N (.leaf d body) := by
  intro e he; simp only [dimExprs] at he; exact h e he
theorem DE_loop {k N : ℕ} {c : E} {b : Block} (hc : c.maxv N [] < Kd k N) (h : DE k N b) :
    DE k N (.loop c b) := by
  intro e he
  simp only [dimExprs, List.mem_cons] at he
  rcases he with rfl | he
  · exact hc
  · exact h e he
theorem dimExprsL_mem : ∀ (bs : List Block) (e : E), e ∈ dimExprsL bs → ∃ b ∈ bs, e ∈ dimExprs b
  | [], e, h => by simp [dimExprsL] at h
  | b :: bs, e, h => by
    simp only [dimExprsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', h'⟩ := dimExprsL_mem bs e h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
theorem DE_seq {k N : ℕ} {bs : List Block} (h : ∀ b ∈ bs, DE k N b) : DE k N (.seq bs) := by
  intro e he
  simp only [dimExprs] at he
  obtain ⟨b, hb, h'⟩ := dimExprsL_mem bs e he
  exact h b hb e h'
theorem cmax_loop_le {c : E} {b : Block} {C : ℕ} (h : cmax b ≤ C) : cmax (.loop c b) ≤ C := by
  simpa [cmax] using h
theorem cmaxL_le : ∀ (bs : List Block) (C : ℕ), (∀ b ∈ bs, cmax b ≤ C) → cmaxL bs ≤ C
  | [], _, _ => by simp [cmaxL]
  | b :: bs, C, h => by
    simp only [cmaxL, max_le_iff]
    exact ⟨h b (by simp), cmaxL_le bs C (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))⟩
theorem cmax_seq_le {bs : List Block} {C : ℕ} (hl : bs.length ≤ C) (h : ∀ b ∈ bs, cmax b ≤ C) :
    cmax (.seq bs) ≤ C := by
  simp only [cmax, max_le_iff]; exact ⟨hl, cmaxL_le bs C h⟩
theorem rb_cmax_csSum (t : ℕ) (hE WE : E) (S : E → E → E → BBody) (C : ℕ)
    (h : ∀ p, BBody.cmax (S (.v (t + 2)) (.c p) (.v (t + 4))) ≤ C) :
    cmax (csSum t hE WE S) ≤ C := by
  have h0 := h 0; have h1 := h 1
  simp only [csSum, cmax, csSumBody, faBody, BBody.cmax, BRef.cmax, cpy, List.foldr_nil, max_le_iff,
    Nat.zero_le, and_true, true_and, max_self]
  omega
section dims
variable (k N : ℕ) (hk : 0 < k)
theorem pb_kd : PB k N + 1 < Kd k N ∧ 8 ≤ PB k N ∧ 16 ≤ Kd k N ∧ 4 * (N + 2) ≤ PB k N := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N 0
  omega
theorem treeDims_DE (hE : E) (hm : hE.maxv N [] ≤ PB k N) (h2 : 2 ^ hE.eval N [] ≤ PB k N) :
    ∀ e ∈ treeDims hE, e.maxv N [] < Kd k N := by
  have := pb_kd k N
  have := CE.eval_le_maxv N hE []
  simp only [treeDims, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, E.maxv, E.eval, max_lt_iff]
  omega
theorem csSumDims_DE (hE WE : E) (hm : hE.maxv N [] ≤ PB k N) (h2 : 2 ^ hE.eval N [] ≤ PB k N)
    (hW : WE.maxv N [] ≤ PB k N) : ∀ e ∈ csSumDims hE WE, e.maxv N [] < Kd k N := by
  have := pb_kd k N
  have := CE.eval_le_maxv N hE []
  simp only [csSumDims, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, E.maxv, E.eval, max_lt_iff]
  omega
include hk in
theorem root_DE (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) :
    DE k N (roundRoot k BI MO NO) := by
  have hP := pb_kd k N
  obtain ⟨h1, h2⟩ := mxP_lE k N [] hk
  obtain ⟨h3, h4⟩ := mxP_hNE k N [] hk
  obtain ⟨h5, h6⟩ := mxP_wE k N [] hk
  obtain ⟨h7, h8⟩ := mxP_2hNE k N [] hk
  have h9 := mxP_hZ k N [] hk
  have h10 := mxP_hCand k N [] hk
  have h11 := mx_hKE k N [] hk
  have h12 := pow_hK k N hk
  have h13 := mx_kE k N [] hk
  have h14 : (N + 2) ^ (9 * k + 8) ≤ PB k N := pb_ge k N hk _ (by omega)
  have h15 := mx_tE k N [] hk
  have h16 := pw_hNL k N hk
  have h17 := pw_3L k N hk
  have h18 := pow_hN N
  have eT := CE.eval_le_maxv N (tE k) []
  have cN : E.N.maxv N [] < Kd k N := by simp only [E.maxv]; omega
  have cN1 : (E.add .N (.c 1)).maxv N [] < Kd k N := by simp only [E.maxv, E.eval, max_lt_iff]; omega
  have c2 : ∀ j, j ≤ 10 → (E.c j).maxv N [] < Kd k N := fun j hj => by simp only [E.maxv]; omega
  have cK : (kE k).maxv N [] < Kd k N := by omega
  have cW : (wE k).maxv N [] < Kd k N := by omega
  have cT : (E.add (tE k) (.c 1)).maxv N [] < Kd k N := by
    simp only [E.maxv, E.eval, max_lt_iff]; omega
  have dNE : ∀ e ∈ treeDims hNE, e.maxv N [] < Kd k N :=
    treeDims_DE k N hNE h3 (by rw [eval_hNE]; simp only [hNc] at h18; omega)
  have tab : DE k N (tabBlk k MO NO) := by
    unfold tabBlk
    refine DE_seq ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h <;> subst h
    · exact DE_loop (c2 2 (by omega)) (DE_loop cK (DE_loop cN1 (DE_loop (c2 4 (by omega))
        (DE_loop (c2 2 (by omega)) (DE_loop cW (DE_leaf dNE))))))
    · exact DE_loop (c2 2 (by omega)) (DE_loop cK (DE_loop (c2 2 (by omega)) (DE_leaf
        (treeDims_DE k N _ h7 (by simp only [E.eval, eval_hNE]; simp only [hNc] at h8; omega)))))
  have rnd : DE k N (rndBlk k BI) := by
    unfold rndBlk
    refine DE_loop cT (DE_seq ?_)
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h <;> subst h
    · refine DE_loop cN1 (DE_loop (c2 4 (by omega)) (DE_leaf ?_))
      simp only [csDims, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, E.maxv]
      omega
    · exact DE_loop cK (DE_loop cN1 (DE_leaf (csSumDims_DE k N _ _ h10
        (by simp only [hCand, dotH, E.eval, eval_lE]; simp only [Lc] at h17; omega) h5)))
    · exact DE_loop cK (DE_loop cN (DE_loop cN (DE_leaf (csSumDims_DE k N _ _ h9
        (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]; simp only [Lc, hNc] at h16
            have : 2 ^ (Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N))) ≤
              4 * 2 ^ (Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N)) := by
              rw [show Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N)) =
                Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N) by omega]; omega
            omega) h5))))
    · exact DE_loop cK (DE_loop cN (DE_loop cN (DE_leaf (csSumDims_DE k N _ _ h9
        (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]; simp only [Lc, hNc] at h16
            have : 2 ^ (Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N))) ≤
              4 * 2 ^ (Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N)) := by
              rw [show Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N)) =
                Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N) by omega]; omega
            omega) h5))))
    · refine DE_loop cK ?_
      intro e he
      have e2 : 2 ^ (hNc N + 2 + Lc k N) = 2 * 2 ^ (hNc N + 1 + Lc k N) := by
        rw [show hNc N + 2 + Lc k N = (hNc N + 1 + Lc k N) + 1 by omega, pow_succ]; ring
      exact Berk.berk_dimExprs_maxv N (Kd k N) 4 .N hNE (lE k) (wE k) _ N (hNc N) (Lc k N) rfl
        (by rw [eval_hNE]) (by rw [eval_lE]) (by omega) (by omega) (by omega)
        (by simp only [E.maxv]; omega) (by omega) (by omega) (by omega) e he
    · refine DE_loop cK (DE_loop cN1 (DE_leaf ?_))
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, E.maxv]
      omega
    · exact DE_loop cK (DE_loop cK (DE_loop (c2 2 (by omega)) (DE_leaf dNE)))
    · exact DE_loop cK (DE_leaf (treeDims_DE k N _ h11 (by rw [eval_hKE]; simp only [hKc] at h12; omega)))
    · exact DE_loop cN1 (DE_leaf (csSumDims_DE k N _ _ h11
        (by rw [eval_hKE]; simp only [hKc] at h12; omega) h5))
  have fin : DE k N (.loop .N (.loop .N (finLeaf k BI))) :=
    DE_loop cN (DE_loop cN (DE_leaf (csSumDims_DE k N _ _ h9
        (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]; simp only [Lc, hNc] at h16
            have : 2 ^ (Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N))) ≤
              4 * 2 ^ (Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N)) := by
              rw [show Nat.clog 2 (N + 1) + (1 + Nat.clog 2 (Z.Wfun k N)) =
                Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N) by omega]; omega
            omega) h5)))
  unfold roundRoot
  refine DE_seq ?_
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h <;> subst h
  · exact tab
  · exact rnd
  · exact fin
end dims
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
theorem root_CM (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hBIc : ∀ a b c d e, BRef.cmax (BI a b c d e) = 0)
    (hMOc : ∀ a, BRef.cmax (MO a) = 0) (hNOc : ∀ a, BRef.cmax (NO a) = 0) :
    cmax (roundRoot k BI MO NO) ≤ 9 := by
  have tab : cmax (tabBlk k MO NO) ≤ 9 := by
    unfold tabBlk
    refine cmax_seq_le (by simp) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h <;> subst h <;> repeat' apply cmax_loop_le
    · simp only [faLeaf, tree, cmax, treeBody, BBody.cmax, cpy, hMOc, List.foldr_nil,
        max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · simp only [rlLeaf, tree, cmax, treeBody, BBody.cmax, cpy, hMOc, hNOc, List.foldr_nil,
        max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
  have rnd : cmax (rndBlk k BI) ≤ 9 := by
    unfold rndBlk
    refine cmax_loop_le (cmax_seq_le (by simp) ?_)
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h <;> subst h <;> repeat' apply cmax_loop_le
    · simp only [fbLeaf, fbBody, rST, cmax, BBody.cmax, cpy, bconst, List.foldr_cons,
        List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · refine rb_cmax_csSum _ _ _ _ 9 fun p => ?_
      simp only [dotS, rFA, rFB, BBody.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · refine rb_cmax_csSum _ _ _ _ 9 fun p => ?_
      simp only [dotS, rCAND, BBody.cmax, hBIc, List.foldr_cons, List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · refine rb_cmax_csSum _ _ _ _ 9 fun p => ?_
      simp only [dotS, rZM, BBody.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · refine le_trans (Berk.berk_cmax 4 .N hNE (lE k) (wE k) _ 3 fun _ _ _ _ => ?_) (by omega)
      simp only [rGR, List.foldr_cons, List.foldr_nil]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · simp only [nz2Leaf, rNZ, cmax, BBody.cmax, cpy, List.foldr_cons, List.foldr_nil,
        max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · simp only [cmpLeaf, tree, rNZ2, cmax, treeBody, BBody.cmax, cpy, List.foldr_cons,
        List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · simp only [selLeaf, tree, rRL, rCMP, cmax, treeBody, BBody.cmax, cpy, List.foldr_cons,
        List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
    · refine rb_cmax_csSum _ _ _ _ 9 fun p => ?_
      simp only [selS, rSEL, rCAND, BBody.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
  have fin : cmax (.loop .N (.loop .N (finLeaf k BI))) ≤ 9 := by
    repeat' apply cmax_loop_le
    refine rb_cmax_csSum _ _ _ _ 9 fun p => ?_
    simp only [dotS, rSTfin, BBody.cmax, hBIc, List.foldr_cons, List.foldr_nil, max_le_iff]
    try simp only [BRef.cmax, List.foldr_cons, List.foldr_nil, max_le_iff]
    omega
  unfold roundRoot
  refine cmax_seq_le (by simp) ?_
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h <;> subst h
  · exact tab
  · exact rnd
  · exact fin
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
theorem rb_zipMax_length (xs ys : List E) : (zipMax xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipMax]
  | cons x xs ih => cases ys <;> simp [zipMax, ih, Nat.succ_max_succ]
mutual
theorem rb_fdims_length : ∀ b : Block, (fdims b).length = rank b
  | .leaf dims body => by simp [fdims, rank]
  | .seq bs => by simp [fdims, rank, rb_fdimsL_length bs]
  | .loop cnt b => by simp [fdims, rank, rb_fdims_length b]
theorem rb_fdimsL_length : ∀ bs : List Block, (fdimsL bs).length = rankL bs
  | [] => by simp [fdimsL, rankL]
  | b :: bs => by simp [fdimsL, rankL, rb_zipMax_length, rb_fdims_length b, rb_fdimsL_length bs]
end
theorem rb_mem_indices_iff : ∀ (dims idx : List ℕ), idx ∈ indices dims ↔ List.Forall₂ (· < ·) idx dims
  | [], idx => by cases idx <;> simp [indices]
  | d :: ds, idx => by
    cases idx with
    | nil => simp [indices]
    | cons i is => simp [indices, rb_mem_indices_iff ds is, and_comm]
theorem rb_prod_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.prod ≤ B ^ l.length
  | [], B, _ => by simp
  | x :: xs, B, h => by
    rw [List.prod_cons, List.length_cons, pow_succ, mul_comm (B ^ xs.length)]
    exact Nat.mul_le_mul (h x (by simp)) (rb_prod_le xs B fun y hy => h y (by simp [hy]))
theorem rb_forall2_lt : ∀ (idx ds : List ℕ) (K : ℕ), List.Forall₂ (· < ·) idx ds →
    (∀ d ∈ ds, d ≤ K) → ∀ i ∈ idx, i < K
  | [], _, _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, h, _, _, _ => by cases h
  | a :: as, d :: ds, K, h, hd, i, hi => by
    cases h with
    | cons h1 h2 =>
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact lt_of_lt_of_le h1 (hd d (by simp))
      · exact rb_forall2_lt as ds K h2 (fun x hx => hd x (by simp [hx])) i hi
theorem round_bounded_proof (k : ℕ) (hk : 0 < k) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (cI : ℕ)
    (hBIc : ∀ a b c d e, BRef.cmax (BI a b c d e) = 0)
    (hMOc : ∀ a, BRef.cmax (MO a) = 0) (hNOc : ∀ a, BRef.cmax (NO a) = 0)
    (hBIe : ∀ N σ (M : ℕ) (a b c d e : E), 1 ≤ M → (∀ e' ∈ [a, b, c, d, e], e'.maxv N σ ≤ M) →
      ∀ e' ∈ BRef.exprs (BI a b c d e), e'.maxv N σ ≤ M * (N + 2) ^ cI)
    (hMOe : ∀ N σ (M : ℕ) (a : E), 1 ≤ M → a.maxv N σ ≤ M →
      ∀ e' ∈ BRef.exprs (MO a), e'.maxv N σ ≤ M * (N + 2) ^ cI)
    (hNOe : ∀ N σ (M : ℕ) (a : E), 1 ≤ M → a.maxv N σ ≤ M →
      ∀ e' ∈ BRef.exprs (NO a), e'.maxv N σ ≤ M * (N + 2) ^ cI) :
    ∃ c : ℕ, ∀ (N self : ℕ),
      (∀ e ∈ ((roundRoot k BI MO NO).compile self).dims, e.maxv N [] < (N + 2) ^ c) ∧
      (((roundRoot k BI MO NO).compile self).dimsN N).prod < (N + 2) ^ c ∧
      (∀ idx ∈ indices (((roundRoot k BI MO NO).compile self).dimsN N),
        ∀ e ∈ ((roundRoot k BI MO NO).compile self).body.exprs, e.maxv N idx < (N + 2) ^ c) := by
  refine ⟨400 * k + 400 + cI, fun N self => ?_⟩
  have hP := pb_kd k N
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  have hcm := root_CM k BI MO NO hBIc hMOc hNOc
  have hKc : Kd k N < (N + 2) ^ (400 * k + 400 + cI) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hBc : Bm k N cI < (N + 2) ^ (400 * k + 400 + cI) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hK16 : Kd k N ^ 16 < (N + 2) ^ (400 * k + 400 + cI) := by
    rw [Kd, ← pow_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hdims := flatDims_maxv_lt (roundRoot k BI MO NO) self N (Kd k N) (by omega) (by omega)
    (root_DE k N hk BI MO NO)
  have hent : ∀ d ∈ ((roundRoot k BI MO NO).compile self).dimsN N, d < Kd k N := by
    intro d hd
    simp only [Decl.dimsN, List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    exact lt_of_le_of_lt (CE.eval_le_maxv N e []) (hdims e he)
  have hlen : (((roundRoot k BI MO NO).compile self).dimsN N).length = 16 := by
    simp only [Decl.dimsN, List.length_map, Block.compile, flatDims, rb_fdims_length,
      roundR_eq_proof, roundR]
  refine ⟨fun e he => lt_trans (hdims e he) hKc, ?_, ?_⟩
  · calc _ ≤ Kd k N ^ 16 := hlen ▸ rb_prod_le _ _ (fun x hx => (hent x hx).le)
      _ < _ := hK16
  · intro idx hidx e he
    have hσ : ∀ i ∈ idx, i < Kd k N :=
      rb_forall2_lt idx _ _ ((rb_mem_indices_iff _ _).1 hidx) (fun d hd => (hent d hd).le)
    have hg : ∀ j, idx.getD j 0 < Kd k N := Berk.rb_getD_lt hσ (by omega)
    have hMO : ∀ a : E, a.maxv N idx ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (MO a), e.maxv N idx ≤ Bm k N cI :=
      fun a ha e he => le_trans (hMOe N idx (16 * Kd k N) a (by omega) ha e he) f2
    have hNO : ∀ a : E, a.maxv N idx ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (NO a), e.maxv N idx ≤ Bm k N cI :=
      fun a ha e he => le_trans (hNOe N idx (16 * Kd k N) a (by omega) ha e he) f2
    have hBI : ∀ a b c d e : E, a.maxv N idx ≤ 16 * Kd k N → b.maxv N idx ≤ 16 * Kd k N →
        c.maxv N idx ≤ 16 * Kd k N → d.maxv N idx ≤ 16 * Kd k N → e.maxv N idx ≤ 16 * Kd k N →
        ∀ x ∈ BRef.exprs (BI a b c d e), x.maxv N idx ≤ Bh k N cI := by
      intro a b c d e ha hb hc hd he' x hx
      have := hBIe N idx (16 * Kd k N) a b c d e (by omega) (by
        intro e' h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl | rfl | rfl <;> assumption) x hx
      omega
    have hLB := root_LB k N cI idx hk hg hσ hMO hNO hBI
    have := compile_exprs_maxv_lt (roundRoot k BI MO NO) self N (Bm k N cI + 1) idx
      (fun i hi => by have := hσ i hi; omega) (by omega) (by omega)
      (fun path dims body hl e he => Nat.lt_succ_of_le (hLB path dims body hl e he)) e he
    omega
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem round_bounded (k : ℕ) (hk : 0 < k) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (cI : ℕ)
    (hBIc : ∀ a b c d e, BRef.cmax (BI a b c d e) = 0)
    (hMOc : ∀ a, BRef.cmax (MO a) = 0) (hNOc : ∀ a, BRef.cmax (NO a) = 0)
    (hBIe : ∀ N σ (M : ℕ) (a b c d e : E), 1 ≤ M → (∀ e' ∈ [a, b, c, d, e], e'.maxv N σ ≤ M) →
      ∀ e' ∈ BRef.exprs (BI a b c d e), e'.maxv N σ ≤ M * (N + 2) ^ cI)
    (hMOe : ∀ N σ (M : ℕ) (a : E), 1 ≤ M → a.maxv N σ ≤ M →
      ∀ e' ∈ BRef.exprs (MO a), e'.maxv N σ ≤ M * (N + 2) ^ cI)
    (hNOe : ∀ N σ (M : ℕ) (a : E), 1 ≤ M → a.maxv N σ ≤ M →
      ∀ e' ∈ BRef.exprs (NO a), e'.maxv N σ ≤ M * (N + 2) ^ cI) :
    ∃ c : ℕ, ∀ (N self : ℕ),
      (∀ e ∈ ((roundRoot k BI MO NO).compile self).dims, e.maxv N [] < (N + 2) ^ c) ∧
      (((roundRoot k BI MO NO).compile self).dimsN N).prod < (N + 2) ^ c ∧
      (∀ idx ∈ indices (((roundRoot k BI MO NO).compile self).dimsN N),
        ∀ e ∈ ((roundRoot k BI MO NO).compile self).body.exprs, e.maxv N idx < (N + 2) ^ c)  :=
  @CommutativeRankNC.Approximation.UC.Round.round_bounded_proof k hk BI MO NO cI hBIc hMOc hNOc hBIe hMOe hNOe
end CommutativeRankNC.Approximation.UC.Round
end


