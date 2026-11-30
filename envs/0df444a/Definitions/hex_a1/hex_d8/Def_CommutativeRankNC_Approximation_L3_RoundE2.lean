-- Prove2me | Definitions.hex_a1.hex_d8.Def_CommutativeRankNC_Approximation_L3_RoundE2
-- name    : CommutativeRankNC_Approximation_L3_RoundE2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:36:41.831992+00:00
-- url     : https://prove2.me/theorems/a1d87c44-e307-5c55-8dfa-b06ac99e2251
-- title:
--   Boosting rounds as a circuit block (part 6): size bounds
-- statement:
--   Polynomial size bounds for the round component, part 2: bounds for the candidate, Gram and Berkowitz subtrees.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_e6.hex_69.Def_CommutativeRankNC_Approximation_L3_RoundE
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
abbrev Bh (k N cI : ℕ) : ℕ := (N + 2) ^ (20 * k + 27 + cI)
theorem bh_facts (k N cI : ℕ) :
    2 * Bh k N cI + 2 ≤ Bm k N cI ∧ 16 * Kd k N * (N + 2) ^ cI + 32 * Kd k N ≤ Bh k N cI ∧
      Kd k N ≤ Bh k N cI := by
  have e2 : Bm k N cI = Bh k N cI * (N + 2) ^ 2 := by
    simp only [Bm, Bh]; rw [← pow_add]; congr 1; omega
  have e3 : Bh k N cI = Kd k N * (N + 2) ^ cI * (N + 2) ^ 6 := by
    simp only [Bh, Kd]; rw [← pow_add, ← pow_add]; ring_nf
  have h2 : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : 2 ^ 6 ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hc : 1 ≤ (N + 2) ^ cI := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1 ≤ Bh k N cI := Nat.one_le_pow _ _ (by omega)
  have hK1 : 1 ≤ Kd k N := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; have := Nat.mul_le_mul_left (Bh k N cI) h2; simp only [Nat.reducePow] at this; omega
  · rw [e3]; have := Nat.mul_le_mul_left (Kd k N * (N + 2) ^ cI) h6
    simp only [Nat.reducePow] at this
    have : Kd k N ≤ Kd k N * (N + 2) ^ cI := Nat.le_mul_of_pos_right _ (by omega)
    rw [show 16 * Kd k N * (N + 2) ^ cI = (Kd k N * (N + 2) ^ cI) * 16 by ring]; omega
  · rw [e3]
    have a1 : Kd k N ≤ Kd k N * (N + 2) ^ cI := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : Kd k N * (N + 2) ^ cI ≤ Kd k N * (N + 2) ^ cI * (N + 2) ^ 6 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    omega
theorem rb_dotS_bd {N B : ℕ} {σ : List ℕ} (LW : E) (L : ℕ) (hL : LW.eval N σ = L)
    (hLm : LW.maxv N σ < B) (hP : 2 ^ L < B)
    (mk : E → E) (X Y : E → E → E → BRef) (k p b : E) (hk : k.maxv N σ < 2 * B + 2)
    (hb : b.maxv N σ < 2 * B + 2)
    (hmk : (dotI LW k).maxv N σ < 2 * B + 2 → (mk (dotI LW k)).maxv N σ < 2 * B + 2)
    (hX : (dotI LW k).maxv N σ < 2 * B + 2 → (dotJ LW k).maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (X (dotI LW k) p (dotJ LW k)), e.maxv N σ < 2 * B + 2)
    (hY : (dotI LW k).maxv N σ < 2 * B + 2 → (dotQ LW k).maxv N σ < 2 * B + 2 →
      (E.sub b (dotJ LW k)).maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (Y (dotI LW k) (dotQ LW k) (.sub b (dotJ LW k))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (dotS LW mk X Y k p b), e.maxv N σ < 2 * B + 2 := by
  have hI : (dotI LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotI, E.maxv, E.eval, hL, max_lt_iff]; omega
  have hJ : (dotJ LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotJ, E.maxv, hL, max_lt_iff]; omega
  have hQ' : (dotQ LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotQ, E.maxv, E.eval, hL, max_lt_iff]; omega
  have hS : (E.sub b (dotJ LW k)).maxv N σ < 2 * B + 2 := by
    simp only [E.maxv, max_lt_iff]; omega
  have h1 := hmk hI
  have h2 := hX hI hJ
  have h3 := hY hI hQ' hS
  simp only [dotS, BBody.exprs, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.append_nil]
  exact ⟨by simp only [E.maxv]; omega, h1, hb, hJ, trivial, h2, h3⟩
section leaves
variable (k N cI : ℕ) (σ : List ℕ) (hk : 0 < k) (hg : ∀ j, σ.getD j 0 < Kd k N)
  (hσ : ∀ i ∈ σ, i < Kd k N)
include hg hk in
theorem dot_args (j : ℕ) :
    (dotI (lE k) (.v j)).maxv N σ ≤ 16 * Kd k N ∧ (dotQ (lE k) (.v j)).maxv N σ ≤ 16 * Kd k N ∧
      (dotJ (lE k) (.v j)).maxv N σ ≤ 16 * Kd k N ∧ (dotQ (lE k) (.v j)).eval N σ < 2 ∧
      (dotJ (lE k) (.v j)).eval N σ < 2 ^ Lc k N ∧ (dotI (lE k) (.v j)).eval N σ ≤ σ.getD j 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N 0
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  have h3 := pow_L_pp k N
  have h4 : (N + 2) ^ (8 * k + 13) ≤ PB k N := pb_ge k N hk _ (by omega)
  have gj := hg j
  have hpos : 0 < 2 ^ Lc k N := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dotI, E.maxv, E.eval, eval_lE, max_le_iff]; simp only [Lc] at h3; omega
  · simp only [dotQ, E.maxv, E.eval, eval_lE, max_le_iff]; simp only [Lc] at h3; omega
  · simp only [dotJ, E.maxv, E.eval, eval_lE, max_le_iff]; simp only [Lc] at h3; omega
  · simp only [dotQ, E.eval]; exact Nat.mod_lt _ (by norm_num)
  · simp only [dotJ, E.eval, eval_lE]; exact Nat.mod_lt _ (by positivity)
  · simp only [dotI, E.eval]; exact Nat.div_le_self _ _
theorem pw_3L (hk : 0 < k) : 2 ^ (2 + (1 + Lc k N)) ≤ PB k N := by
  have h := pw_hNL k N hk
  have : 2 ^ (2 + (1 + Lc k N)) ≤ 4 * 2 ^ (hNc N + 1 + Lc k N) := by
    rw [show 2 + (1 + Lc k N) = 2 + (1 + Lc k N) by rfl, pow_add]
    have : 2 ^ (1 + Lc k N) ≤ 2 ^ (hNc N + 1 + Lc k N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Nat.reducePow]; omega
  omega
include hg hk hσ in
theorem cand_LB : LB N cI k σ (candLeaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  obtain ⟨h3, h4⟩ := mxP_hNE k N σ hk
  have h5 := mxP_hCand k N σ hk
  have h6 := pw_3L k N hk
  have h7 := pow_L_pp k N
  have h8 : (N + 2) ^ (8 * k + 13) ≤ PB k N := pb_ge k N hk _ (by omega)
  have g1 := hg 1; have g3 := hg 3; have g4 := hg 4; have g7 := hg (5 + 2); have g9 := hg (5 + 4)
  simp only [candLeaf, csSum]
  apply LB_leaf
  intro e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine csSum_exprs_maxv N (Bh k N cI) σ 5 (hCand k) _ (2 + (1 + Lc k N))
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (by omega)
    (by simp only [hCand, dotH, E.eval, eval_lE]) (by omega) (by omega) ?_ e he
  intro p hp
  refine rb_dotS_bd (lE k) (Lc k N) (by rw [eval_lE]) (by omega) (by omega) _ _ _ _ _ _
    (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega)
    (fun _ => by simp only [E.maxv]; omega) ?_ ?_
  · intro hI hJ
    simp only [rFA, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, max_lt_iff]
    omega
  · intro hI hQ hS
    simp only [rFB, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, max_lt_iff]
    simp only [E.maxv, max_lt_iff] at hS
    omega
include hg hk hσ in
theorem zm_LB {BI : E → E → E → E → E → BRef}
    (hBI : ∀ a b c d e : E, a.maxv N σ ≤ 16 * Kd k N → b.maxv N σ ≤ 16 * Kd k N →
      c.maxv N σ ≤ 16 * Kd k N → d.maxv N σ ≤ 16 * Kd k N → e.maxv N σ ≤ 16 * Kd k N →
      ∀ x ∈ BRef.exprs (BI a b c d e), x.maxv N σ ≤ Bh k N cI) :
    LB N cI k σ (zmLeaf k BI) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  have h5 := mxP_hCand k N σ hk
  have h5' := mxP_hZ k N σ hk
  have h6 := pw_hNL k N hk
  have h7 := pow_L_pp k N
  have h8 : (N + 2) ^ (8 * k + 13) ≤ PB k N := pb_ge k N hk _ (by omega)
  have g3 := hg 3; have g4 := hg 4; have g5 := hg 5; have g8 := hg (6 + 2); have g10 := hg (6 + 4)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dot_args k N σ hk hg (6 + 2)
  simp only [zmLeaf, csSum]
  apply LB_leaf
  intro e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine csSum_exprs_maxv N (Bh k N cI) σ 6 (hZ k) _ (hNc N + (1 + Lc k N))
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (by omega)
    (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]) (by omega)
    (by rw [show hNc N + (1 + Lc k N) = hNc N + 1 + Lc k N by omega]; omega) ?_ e he
  intro p hp
  refine rb_dotS_bd (lE k) (Lc k N) (by rw [eval_lE]) (by omega) (by omega) _ _ _ _ _ _
    (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega)
    (fun _ => by simp only [isLt, E.maxv, max_lt_iff]; omega) ?_ ?_
  · intro hI hJ
    simp only [rCAND, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, max_lt_iff]
    omega
  · intro hI hQ hS x hx
    have := hBI _ _ _ _ _ d1 (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega) d2
      (by simp only [E.maxv, max_le_iff]; omega) x hx
    omega
include hg hk hσ in
theorem gr_LB : LB N cI k σ (grLeaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  have h5' := mxP_hZ k N σ hk
  have h6 := pw_hNL k N hk
  have h7 := pow_L_pp k N
  have h8 : (N + 2) ^ (8 * k + 13) ≤ PB k N := pb_ge k N hk _ (by omega)
  have g3 := hg 3; have g4 := hg 4; have g5 := hg 5; have g8 := hg (6 + 2); have g10 := hg (6 + 4)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dot_args k N σ hk hg (6 + 2)
  simp only [grLeaf, csSum]
  apply LB_leaf
  intro e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine csSum_exprs_maxv N (Bh k N cI) σ 6 (hZ k) _ (hNc N + (1 + Lc k N))
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (by omega)
    (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]) (by omega)
    (by rw [show hNc N + (1 + Lc k N) = hNc N + 1 + Lc k N by omega]; omega) ?_ e he
  intro p hp
  refine rb_dotS_bd (lE k) (Lc k N) (by rw [eval_lE]) (by omega) (by omega) _ _ _ _ _ _
    (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega)
    (fun _ => by simp only [isLt, E.maxv, max_lt_iff]; omega) ?_ ?_
  · intro hI hJ
    simp only [rZM, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, max_lt_iff]
    omega
  · intro hI hQ hS
    simp only [rZM, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, max_lt_iff]
    simp only [E.maxv, max_lt_iff] at hS
    omega
include hg hk hσ in
theorem st_LB : LB N cI k σ (stLeaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  have h4 := mx_hKE k N σ hk
  have h5 := pow_hK k N hk
  have h6 := mx_kE k N σ hk
  have h7 : (N + 2) ^ (9 * k + 8) ≤ PB k N := pb_ge k N hk _ (by omega)
  have h9 := mxP_hCand k N σ hk
  have g3 := hg 3; have g6 := hg (4 + 2); have g8 := hg (4 + 4)
  simp only [stLeaf, csSum]
  apply LB_leaf
  intro e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine csSum_exprs_maxv N (Bh k N cI) σ 4 (hKE k) _ (hKc k N)
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (by omega)
    (by rw [eval_hKE]) (by omega) (by simp only [hKc] at h5 ⊢; omega) ?_ e he
  intro p hp
  simp only [selS, isLt, rSEL, rCAND, BBody.exprs, BRef.exprs, List.forall_mem_cons,
    List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    List.append_nil, E.maxv, E.eval, max_lt_iff]
  omega
include hg hk hσ in
theorem fin_LB {BI : E → E → E → E → E → BRef}
    (hBI : ∀ a b c d e : E, a.maxv N σ ≤ 16 * Kd k N → b.maxv N σ ≤ 16 * Kd k N →
      c.maxv N σ ≤ 16 * Kd k N → d.maxv N σ ≤ 16 * Kd k N → e.maxv N σ ≤ 16 * Kd k N →
      ∀ x ∈ BRef.exprs (BI a b c d e), x.maxv N σ ≤ Bh k N cI) :
    LB N cI k σ (finLeaf k BI) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨b1, b2, b3⟩ := bh_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  have h4 := mx_hKE k N σ hk
  have h5' := mxP_hZ k N σ hk
  have h6 := pw_hNL k N hk
  have h7 := pow_L_pp k N
  have h8 : (N + 2) ^ (8 * k + 13) ≤ PB k N := pb_ge k N hk _ (by omega)
  have h9 := mx_tE k N σ hk
  have g1 := hg 1; have g2 := hg 2; have g5 := hg (3 + 2); have g7 := hg (3 + 4)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dot_args k N σ hk hg (3 + 2)
  simp only [finLeaf, csSum]
  apply LB_leaf
  intro e he
  suffices key : e.maxv N σ < 2 * Bh k N cI + 2 by omega
  refine csSum_exprs_maxv N (Bh k N cI) σ 3 (hZ k) _ (hNc N + (1 + Lc k N))
    (fun i hi => lt_of_lt_of_le (hσ i hi) b3) (by omega)
    (by simp only [hZ, dotH, E.eval, eval_lE, eval_hNE]) (by omega)
    (by rw [show hNc N + (1 + Lc k N) = hNc N + 1 + Lc k N by omega]; omega) ?_ e he
  intro p hp
  refine rb_dotS_bd (lE k) (Lc k N) (by rw [eval_lE]) (by omega) (by omega) _ _ _ _ _ _
    (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega)
    (fun _ => by simp only [isLt, E.maxv, max_lt_iff]; omega) ?_ ?_
  · intro hI hJ
    simp only [rSTfin, BRef.exprs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, max_lt_iff]
    omega
  · intro hI hQ hS x hx
    have := hBI _ _ _ _ _ d1 (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega) d2
      (by simp only [E.maxv, max_le_iff]; omega) x hx
    omega
end leaves
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
theorem rb_exprs_loc (a : ℕ) (p : List ℕ) (d : List E) :
    BRef.exprs (.loc a p d) = d := rfl
theorem rb_getD_lt {B : ℕ} {σ : List ℕ} (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (j : ℕ) :
    σ.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : σ[j]? with
  | none => simp; omega
  | some a => simpa using hσ a (List.mem_of_getElem? h)
theorem berk_exprs_maxv_rb (N B : ℕ) (σ : List ℕ) (t : ℕ) (sE GE LE WE : E)
    (X : E → E → E → E → BRef) (s G L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hs : ∀ σ', sE.eval N σ' = s) (hG : ∀ σ', GE.eval N σ' = G)
    (hL : ∀ σ', LE.eval N σ' = L)
    (hB : 10 < B) (hsB : s + 1 < B) (h2 : 2 ^ (G + 2 + L) < B)
    (hsm : sE.maxv N σ < B) (hGm : GE.maxv N σ < B) (hLm : LE.maxv N σ < B)
    (hWm : WE.maxv N σ < B)
    (hXe : ∀ eu ev ep eb : E, eu.maxv N σ < 2 * B + 2 → ev.maxv N σ < 2 * B + 2 →
      ep.maxv N σ < B → eb.maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (X eu ev ep eb), e.maxv N σ < 2 * B + 2) :
    ∀ q dims body, leafAt (berk t sE GE LE WE X) q = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < 2 * B + 2 := by
  have g := rb_getD_lt hσ hB
  have bv : ∀ j, (E.v j).maxv N σ < 2 * B + 2 := fun j => by
    have := g j; simp only [E.maxv]; omega
  have bc : ∀ p, p < 2 → (E.c p).maxv N σ < 2 * B + 2 := fun p hp => by simp only [E.maxv]; omega
  have bcB : ∀ p, p < 2 → (E.c p).maxv N σ < B := fun p hp => by simp only [E.maxv]; omega
  have g1 := g (t + 1); have g2 := g (t + 2); have g3 := g (t + 3); have g4 := g (t + 4)
  have g5 := g (t + 5); have g6 := g (t + 6); have g7 := g (t + 7); have g8 := g (t + 8)
  have := g (t + 2 + 2); have := g (t + 2 + 4); have := g (t + 3 + 2); have := g (t + 3 + 4)
  have := g (t + 4 + 2); have := g (t + 4 + 4); have := g (t + 5 + 2); have := g (t + 5 + 4)
  have := g (t + 7 + 2); have := g (t + 7 + 4)
  have hn := Nat.lt_two_pow_self (n := G + 2 + L)
  have hLL := Nat.lt_two_pow_self (n := L)
  have hL4 : 4 * 2 ^ L ≤ 2 ^ (G + 2 + L) := by
    rw [show G + 2 + L = G + (L + 2) by omega, pow_add, pow_add]
    have : 2 ^ L * 2 ^ 2 ≤ 2 ^ G * (2 ^ L * 2 ^ 2) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hGL : 2 ^ (G + 1 + L) ≤ 2 ^ (G + 2 + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMe : (hM GE LE).eval N σ = G + 1 + L := by simp only [hM, dotH, E.eval, hG, hL]; omega
  have hMm : (hM GE LE).maxv N σ < B := by
    simp only [hM, dotH, E.maxv, E.eval, hG, hL, max_lt_iff]; omega
  have hQe : (hQ GE LE).eval N σ = G + 2 + L := by simp only [hQ, dotH, E.eval, hG, hL]; omega
  have hQm : (hQ GE LE).maxv N σ < B := by
    simp only [hQ, dotH, E.maxv, E.eval, hG, hL, max_lt_iff]; omega
  have hPL : 2 ^ L < B := by omega
  have hQB : ∀ j, (dotQ LE (.v j)).maxv N σ < B := by
    intro j; have := g j; simp only [dotQ, E.maxv, E.eval, hL σ, max_lt_iff]; omega
  have bPRD := csSum_exprs_maxv N B σ (t + 7) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => Round.rb_dotS_bd LE L (hL σ) hLm hPL (fun w => ltE w sE)
      (fun w p b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.add (.v (t + 4)) (.c 1)) (.c 2)) (.v (t + 5)) w p b)
      (fun w q b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.v (t + 4)) (.c 2)) w (.v (t + 6)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bWV := csSum_exprs_maxv N B σ (t + 4) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => Round.rb_dotS_bd LE L (hL σ) hLm hPL (mkR sE (.v (t + 1)))
      (fun u p b => X (.v (t + 1)) u p b)
      (fun u q b => rMX t GE (.v (t + 1)) (.v (t + 2)) u (.v (t + 3)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => hXe _ _ _ _ (bv _) hI (bcB p hp) hJ)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bTT := csSum_exprs_maxv N B σ (t + 3) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => Round.rb_dotS_bd LE L (hL σ) hLm hPL (mkR sE (.v (t + 1)))
      (fun w p b => rWV t GE LE (.v (t + 1)) (.v (t + 2)) w p b)
      (fun w q b => X w (.v (t + 1)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => hXe _ _ _ _ hI (bv _) (hQB _) hS))
  have bPP := csSum_exprs_maxv N B σ (t + 5) (hQ GE LE) _ (G + 2 + L) hσ hB hQe hQm h2
    (fun p hp => Round.rb_dotS_bd LE L (hL σ) hLm hPL (fun e => leE e (.v (t + 4)))
      (fun e p b => rPM t (.sub (.v (t + 1)) (.c 1)) (.mul (.c 2) (.v (t + 3))) e p b)
      (fun e q b => rPM t (.sub (.v (t + 1)) (.c 1)) (.add (.mul (.c 2) (.v (t + 3))) (.c 1))
        (.sub (.v (t + 4)) e) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bNG1 := csSum_exprs_maxv N B σ (t + 2) (.c 1) (negS (fun p b => X (.v (t + 1)) (.v (t + 1)) p b))
    1 hσ hB rfl (by simp only [E.maxv]; omega) (by omega)
    (fun p hp => by
      have hx := hXe (.v (t + 1)) (.v (t + 1)) (.c p) (.v (t + 2 + 4)) (bv _) (bv _) (bcB p hp) (bv _)
      simp only [negS, hx, BBody.exprs, bconst, List.forall_mem_cons, List.forall_mem_append,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
        E.maxv, max_lt_iff]
      simp only [eq_true hx, true_and, and_true]; omega)
  have bNG2 := csSum_exprs_maxv N B σ (t + 3) (.c 1)
    (negS (fun p b => rTT t GE LE (.v (t + 1)) (.v (t + 2)) p b))
    1 hσ hB rfl (by simp only [E.maxv]; omega) (by omega)
    (fun p hp => by have := bc p hp; simp only [negS, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
  have bBIN := csBin_exprs_maxv N B σ (t + 2) LE WE (fun p i => rPM t GE (.c 0) (.v (t + 1)) p i) L
    hσ hB (hL σ) hLm (by omega) hWm
    (fun p hp => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
  have bMX : ∀ e ∈ BBody.exprs (mxBody t GE LE X), e.maxv N σ < 2 * B + 2 := by
    have hx := hXe (.v (t + 5)) (.v (t + 6)) (.v (t + 7)) (.v (t + 8)) (bv _) (bv _) (by simp only [E.maxv]; exact g7) (bv _)
    simp only [mxBody, hx, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]
    simp only [eq_true hx, true_and, and_true]; omega
  have bPM : ∀ e ∈ BBody.exprs (pmBody t sE GE LE), e.maxv N σ < 2 * B + 2 := by
    simp only [pmBody, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, rb_exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]
    omega
  intro q dims body hq
  rcases q with _ | ⟨c, q⟩
  · simp [berk, leafAt] at hq
  rcases c with _ | _ | _ | _ | _ | _ | _ | c
  · rcases q with _ | ⟨c, q⟩
    · simp [berk, leafAt, leafAtL, powBlk] at hq
    rcases c with _ | _ | c
    · simp only [berk, leafAt, leafAtL, powBlk, loop4, prdLeaf, csSum] at hq
      rw [Round.rb_body_of_leaf hq]; exact bPRD
    · simp only [berk, leafAt, leafAtL, powBlk, loop4, mxLeaf] at hq
      rw [Round.rb_body_of_leaf hq]; exact bMX
    · simp [berk, leafAt, leafAtL, powBlk] at hq
  · simp only [berk, leafAt, leafAtL, loop3, wvLeaf, csSum] at hq
    rw [Round.rb_body_of_leaf hq]; exact bWV
  · simp only [berk, leafAt, leafAtL, loop2, ttLeaf, csSum] at hq
    rw [Round.rb_body_of_leaf hq]; exact bTT
  · simp only [berk, leafAt, leafAtL, ng1Leaf, csSum] at hq
    rw [Round.rb_body_of_leaf hq]; exact bNG1
  · simp only [berk, leafAt, leafAtL, loop2, ng2Leaf, csSum] at hq
    rw [Round.rb_body_of_leaf hq]; exact bNG2
  · rcases q with _ | ⟨c, q⟩
    · simp [berk, leafAt, leafAtL, polyBlk] at hq
    rcases c with _ | _ | c
    · simp only [berk, leafAt, leafAtL, polyBlk, loop2, ppLeaf, csSum] at hq
      rw [Round.rb_body_of_leaf hq]; exact bPP
    · simp only [berk, leafAt, leafAtL, polyBlk, loop2, pmLeaf] at hq
      rw [Round.rb_body_of_leaf hq]; exact bPM
    · simp [berk, leafAt, leafAtL, polyBlk] at hq
  · simp only [berk, leafAt, leafAtL, binLeaf, csBin] at hq
    rw [Round.rb_body_of_leaf hq]; exact bBIN
  · simp [berk, leafAt, leafAtL] at hq
end Berk
end UC
end CommutativeRankNC.Approximation
end


