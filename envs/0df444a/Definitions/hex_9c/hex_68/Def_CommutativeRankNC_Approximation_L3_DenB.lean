-- Prove2me | Definitions.hex_9c.hex_68.Def_CommutativeRankNC_Approximation_L3_DenB
-- name    : CommutativeRankNC_Approximation_L3_DenB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:28:51.76037+00:00
-- url     : https://prove2.me/theorems/9c68fae1-3864-5016-a17a-b32c5b64b793
-- title:
--   Integer generators: correctness, depth and size
-- statement:
--   Correctness of the integer-generator component: for real slots its carry-save outputs are congruent modulo $2^W$ to the entries of $B^{\mathbb Z}_i$ (and to $0$ for padding slots), with depth $O(L\log N)$ and polynomial size bounds.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_db.hex_93.Def_CommutativeRankNC_Approximation_L3_DenA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Den
open Blk CS
structure DHypD (P : Prog) (N self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb D : ℕ) : Prop where
  hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self)
  hS : ∀ σ, SE.eval N σ = S
  hh : ∀ σ, hE.eval N σ = h
  hW : ∀ σ, WE.eval N σ = W
  hL : ∀ σ, LE.eval N σ = L
  hNb : ∀ σ, NbE.eval N σ = Nb
  h1 : 1 ≤ h
  hSh : S ≤ 2 ^ h
  hWL : W ≤ 2 ^ L
  hNbW : Nb ≤ W
  hNb1 : 1 ≤ Nb
  hrl : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (rl ee) ∧ refD P N self ctx R σ (rl ee) ≤ D
  hsg : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (sg ee) ∧ refD P N self ctx R σ (sg ee) ≤ D
  hmg : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (mg ee bb) ∧ refD P N self ctx R σ (mg ee bb) ≤ D
  hdn : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (dn ee bb) ∧ refD P N self ctx R σ (dn ee bb) ≤ D
section D
variable {P : Prog} {N self : ℕ} {SE hE WE LE NbE : E}
    {rl sg : E → BRef} {mg dn : E → E → BRef} {S h W L Nb D : ℕ}
    (H : DHypD P N self SE hE WE LE NbE rl sg mg dn S h W L Nb D)
include H
theorem aux_dep (e j : ℕ) (he : e < S) (hj : j < 3) :
    dep P N self (padN 10 [0, e, j]) ≤ D + 1 := by
  have hS := DHypD.hS H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, j] := by
    simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, hS]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, j] = padN 10 [0, e, j] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [0] [e, j] hin _ _ rfl
  rw [hf, rank_den] at key
  have hrl0 := DHypD.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [0]) 10 (padN 10 [0, e, j])
    (.v 1) (by simp [E.eval]; exact he)
  have hsg0 := DHypD.hsg H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [0]) 10 (padN 10 [0, e, j])
    (.v 1) (by simp [E.eval]; exact he)
  interval_cases j <;>
    (refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, hrl0.1, hsg0.1])).trans ?_;
     simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD]; omega)
theorem den0_dep (e p b : ℕ) (he : e ≤ S) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [1, e, p, b]) ≤ D + 2 := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hNb := DHypD.hNb H
  have hNb1 := DHypD.hNb1 H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [1] [e, p, b] := by
    simp [InRange, InRangeL, denRoot, den0Leaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [1] [e, p, b] = padN 10 [1, e, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, den0Leaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [1] [e, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  by_cases heS : e < S
  · have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, 0] := by
      simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, hS]; omega
    have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, 0] = padN 10 [0, e, 0] := by
      simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
    have haux := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1])
      10 (padN 10 [1, e, p, b]) 0 [0] [.v 1, .c 0] [0] [e, 0]
      (by rw [root_loc, hf0]; simp [walk, walkL, denRoot, auxLeaf, E.eval, padN]) hin0
      (by rw [hf0]; simp [padN, lexLt])
    rw [hf0] at haux
    have hA := aux_dep H e 0 heS (by norm_num)
    have hdn0 := DHypD.hdn H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
      (padN 10 [1, e, p, b]) (.v 1) (.c 0) (by simp [E.eval]; exact heS) (by simp [E.eval]; omega)
    have hrl0 := DHypD.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
      (padN 10 [1, e, p, b]) (.v 1) (by simp [E.eval]; exact heS)
    by_cases hbN : b < Nb
    · have hdnb := DHypD.hdn H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
        (padN 10 [1, e, p, b]) (.v 1) (.v 3) (by simp [E.eval]; exact heS) (by simp [E.eval]; exact hbN)
      refine (key ?_).trans ?_
      · simp only [BOk, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_true]
        split_ifs
        · exact ⟨haux.1, hdn0.1⟩
        · exact ⟨hrl0.1, hdnb.1⟩
        all_goals trivial
      · simp only [bd, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_true]
        split_ifs
        · rw [haux.2]; omega
        · omega
        all_goals omega
    · refine (key ?_).trans ?_
      · simp only [BOk, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_true,
          hbN, if_false]
        split_ifs
        · exact ⟨haux.1, hdn0.1⟩
        all_goals trivial
      · simp only [bd, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_true,
          hbN, if_false]
        split_ifs
        · rw [haux.2]; omega
        all_goals omega
  · refine (key ?_).trans ?_
    · simp only [BOk, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_false]
      split_ifs <;> trivial
    · simp only [bd, E.eval, List.getD_eq_getElem?_getD, padN_gi, hS, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, heS, if_false]
      split_ifs <;> omega
theorem mag0_dep (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [2, e, p, b]) ≤ D + 1 := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hNb := DHypD.hNb H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, b] := by
    simp [InRange, InRangeL, denRoot, mag0Leaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, b] = padN 10 [2, e, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, mag0Leaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [2] [e, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hrl0 := DHypD.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [2]) 10
      (padN 10 [2, e, p, b]) (.v 1) (by simp [E.eval]; exact he)
  by_cases hbN : b < Nb
  · have hmgb := DHypD.hmg H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [2]) 10
      (padN 10 [2, e, p, b]) (.v 1) (.v 3) (by simp [E.eval]; exact he) (by simp [E.eval]; exact hbN)
    refine (key ?_).trans ?_
    · simp only [BOk, E.eval, List.getD_eq_getElem?_getD, padN_gi, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hbN, if_true]
      split_ifs
      · exact ⟨hrl0.1, hmgb.1⟩
      all_goals trivial
    · simp only [bd, E.eval, List.getD_eq_getElem?_getD, padN_gi, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hbN, if_true]
      split_ifs <;> omega
  · refine (key ?_).trans ?_
    · simp only [BOk, E.eval, List.getD_eq_getElem?_getD, padN_gi, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hbN, if_false]
      split_ifs <;> trivial
    · simp only [bd, E.eval, List.getD_eq_getElem?_getD, padN_gi, hNb]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hbN, if_false]
      split_ifs <;> omega
theorem v0_dep (e k p b : ℕ) (he : e < S) (hk : k < 2 ^ h) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [3, e, 0, 0, k, p, b]) ≤ D + 3 := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hh := DHypD.hh H
  have h1 := DHypD.h1 H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, 0, k, p, b] := by
    simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, 0, k, p, b] =
      padN 10 [3, e, 0, 0, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [3, 0] [e, 0, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hsl := selN_le e k S he
  have hin1 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [1] [selN e k S, p, b] := by
    simp [InRange, InRangeL, denRoot, den0Leaf, E.eval, hS, hW]; omega
  have hf1 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [1] [selN e k S, p, b] =
      padN 10 [1, selN e k S, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, den0Leaf]
  have href := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0])
      10 (padN 10 [3, e, 0, 0, k, p, b]) 0 [1] [selE (.v 4) (.v 1) SE, .v 5, .v 6] [1]
      [selN e k S, p, b]
      (by rw [root_loc, hf1]; simp [walk, walkL, denRoot, den0Leaf, selE_eval, E.eval, padN, hS])
      hin1 (by rw [hf1]; simp [padN, lexLt])
  rw [hf1] at href
  have hd := den0_dep H (selN e k S) p b hsl hp hb
  refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, href.1])).trans ?_
  simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD, href.2]; omega
theorem vs_dep (e l k p b : ℕ) (he : e < S) (hl1 : 1 ≤ l) (hl : l < h) (hk : k < 2 ^ h)
    (hp : p < 2) (hb : b < W) (B : ℕ)
    (hB : k < 2 ^ (h - 1) → dep P N self (padN 10 [3, e, l - 1, 1, k, 1 + L, 1, 0, 8 + p, b]) ≤ B) :
    dep P N self (padN 10 [3, e, l, 0, k, p, b]) ≤ B + 1 := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hh := DHypD.hh H
  have hL := DHypD.hL H
  have h1 := DHypD.h1 H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, k, p, b] := by
    simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, k, p, b] =
      padN 10 [3, e, l, 0, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [3, 0] [e, l, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hl0 : ¬ l < 1 := by omega
  by_cases hk1 : k < 2 ^ (h - 1)
  · have hin1 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
        [e, l - 1, k, 1 + L, 1, 0, 8 + p, b] := by
      simp [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW,
        hh, hL]
      and_intros <;> first | omega | positivity
    have hf1 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] [e, l - 1, k, 1 + L, 1, 0, 8 + p, b] =
        padN 10 [3, e, l - 1, 1, k, 1 + L, 1, 0, 8 + p, b] := by
      simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
    have href := dn_loc_okD P N self _ (DHypD.hP H)
        (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0])
        10 (padN 10 [3, e, l, 0, k, p, b]) 2 [1] (.sub (.v 2) (.c 1) :: .v 4 :: outE (hD LE) (.v 5) (.v 6))
        [3, 1] [e, l - 1, k, 1 + L, 1, 0, 8 + p, b]
        (by
          rw [hf1]
          simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, pdLeaf, csSum, walk, walkL, outE,
            hD, dotH, E.eval, padN, hL, List.range_succ])
        hin1 (by rw [hf1]; simp [padN, lexLt]; omega)
    rw [hf1] at href
    have hd := hB hk1
    refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk1, href.1])).trans ?_
    simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk1, href.2]; omega
  · refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk1])).trans ?_
    simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk1]
theorem pd_dep (e l k : ℕ) (he : e < S) (hl : l < h) (hk : k < 2 ^ (h - 1)) (Dv : ℕ)
    (hV : ∀ j < 2 ^ h, ∀ p < 2, ∀ b < W, dep P N self (padN 10 [3, e, l, 0, j, p, b]) ≤ Dv) :
    ∀ p < 2, ∀ b < W, dep P N self (padN 10 [3, e, l, 1, k, 1 + L, 1, 0, 8 + p, b]) ≤
      Dv + 1 + 12 * (1 + L) := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hh := DHypD.hh H
  have hL := DHypD.hL H
  have h1 := DHypD.h1 H
  have h2 : 2 * k + 1 < 2 ^ h := by
    have : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] [e, l, k] = some [3, e, l, 1, k] := by
    simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] = 5 := by
    simp [ldepth, ldepthL, denRoot, tTree, pdLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (hD LE) WE).map (E.eval N [])) →
      InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] ([e, l, k] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, List.cons_append, List.nil_append]
    refine ⟨by rw [hS]; exact he, by rw [hh]; exact hl, by simp [E.eval, hh]; exact hk, hdq⟩
  have env := leafEnv_of P N self _ (DHypD.hP H) [3, 1] [e, l, k] [3, e, l, 1, k] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csDot_dep P N self _ 10 5 [3, e, l, 1, k] (.c 0) LE WE _ _ _ 0 L W
    (fun _ => rfl) hL hW env Dv
    (by
      intro s kk p b hs hkk hp hb _ hj
      have hjW : kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, 2 * k, p, kk % 2 ^ L] =
          padN 10 [3, e, l, 0, 2 * k, p, kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k, p, kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1])
        10 (lv0 10 [3, e, l, 1, k] s kk p b) 3 [0] [.mul (.c 2) (.v 4), .c p, dotJ LE (.v 7)]
        [3, 0] [e, l, 2 * k, p, kk % 2 ^ L]
        (by
          rw [hf0]
          simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, vLeaf, walk, walkL, lv0,
            dotJ, E.eval, padN, hL, List.range_succ])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact ⟨this.1, this.2 ▸ hV _ (by omega) p hp _ hjW⟩)
    (by
      intro s kk p b hs hkk hp hb _ hj
      have hq : kk / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hjW : b - kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] =
          padN 10 [3, e, l, 0, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1])
        10 (lv0 10 [3, e, l, 1, k] s kk p b) 3 [0]
        [.add (.mul (.c 2) (.v 4)) (.c 1), dotQ LE (.v 7), .sub (.v 9) (dotJ LE (.v 7))]
        [3, 0] [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L]
        (by
          rw [hf0]
          simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, vLeaf, walk, walkL, lv0,
            dotJ, dotQ, E.eval, padN, hL, List.range_succ])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact ⟨this.1, this.2 ▸ hV _ h2 _ hq _ hjW⟩)
  intro p hp b hb
  have := key p hp b hb
  simpa [csSumOut] using this
theorem vdep (e : ℕ) (he : e < S) : ∀ l, l < h → ∀ k < 2 ^ h, ∀ p < 2, ∀ b < W,
    dep P N self (padN 10 [3, e, l, 0, k, p, b]) ≤ D + 3 + l * (12 * L + 14) := by
  intro l
  induction l with
  | zero => intro _ k hk p hp b hb; simpa using v0_dep H e k p b he hk hp hb
  | succ l ih =>
    intro hl k hk p hp b hb
    have := vs_dep H e (l + 1) k p b he (by omega) hl hk hp hb (D + 2 + (l + 1) * (12 * L + 14))
      (fun hk1 => by
        have := pd_dep H e l k he (by omega) hk1 _ (ih (by omega)) p hp b hb
        simp only [Nat.add_sub_cancel]; nlinarith)
    nlinarith
theorem excl_dep (e : ℕ) (he : e < S) (p b : ℕ) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + p, b]) ≤ D + 2 + h * (12 * L + 14) := by
  have h1 := DHypD.h1 H
  have := pd_dep H e (h - 1) 0 he (by omega) (pow_pos (by norm_num) _) _
    (vdep H e he (h - 1) (by omega)) p hp b hb
  have hh : h = (h - 1) + 1 := by omega
  rw [hh]; simp only [Nat.add_sub_cancel] at this ⊢; nlinarith
theorem q_dep (e : ℕ) (he : e < S) (p b : ℕ) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b]) ≤ D + 1 + (h + 1) * (12 * L + 14) := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hh := DHypD.hh H
  have hL := DHypD.hL H
  have h1 := DHypD.h1 H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e] = some [4, e] := by
    simp [coords, coordsL, denRoot, qLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [4] = 2 := by
    simp [ldepth, ldepthL, denRoot, qLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (hD LE) WE).map (E.eval N [])) →
      InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [4] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, qLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P N self _ (DHypD.hP H) [4] [e] [4, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csDot_dep P N self _ 10 2 [4, e] (.c 0) LE WE _ _ _ 0 L W
    (fun _ => rfl) hL hW env (D + 2 + h * (12 * L + 14))
    (by
      intro s kk p b hs hkk hp hb _ hj
      have hjW : kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, kk % 2 ^ L] =
          padN 10 [2, e, p, kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, mag0Leaf]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, mag0Leaf, E.eval, hS, hW]; omega
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [4])
        10 (lv0 10 [4, e] s kk p b) 0 [2] [.v 1, .c p, dotJ LE (.v 4)]
        [2] [e, p, kk % 2 ^ L]
        (by
          rw [root_loc, hf0]
          simp [denRoot, mag0Leaf, walk, walkL, lv0, dotJ, E.eval, padN, hL])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      have hd := mag0_dep H e p _ he hp hjW
      exact ⟨this.1, by rw [this.2]; omega⟩)
    (by
      intro s kk p b hs hkk hp hb _ hj
      have hq : kk / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hjW : b - kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
          [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] =
          padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
          [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW,
          hh, hL]
        and_intros <;> first | omega | positivity
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [4])
        10 (lv0 10 [4, e] s kk p b) 0 [3, 1]
        (.v 1 :: .sub hE (.c 1) :: .c 0 :: outE (hD LE) (dotQ LE (.v 4)) (.sub (.v 6) (dotJ LE (.v 4))))
        [3, 1] [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L]
        (by
          rw [root_loc, hf0]
          simp [denRoot, tTree, pdLeaf, csSum, walk, walkL, lv0, outE, hD, dotH, dotJ, dotQ, E.eval,
            padN, hL, hh])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact ⟨this.1, this.2 ▸ excl_dep H e he _ _ hq hjW⟩)
  have := key p hp b hb
  simp only [csSumOut] at this
  simp only [List.cons_append, List.nil_append, zero_add] at this
  nlinarith
theorem nq_dep (e : ℕ) (he : e < S) (p b : ℕ) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [5, e, 1, 1, 0, 8 + p, b]) ≤ D + 14 + (h + 1) * (12 * L + 14) := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hL := DHypD.hL H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e] = some [5, e] := by
    simp [coords, coordsL, denRoot, nqLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [5] = 2 := by
    simp [ldepth, ldepthL, denRoot, nqLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (.c 1) WE).map (E.eval N [])) →
      InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [5] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, nqLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P N self _ (DHypD.hP H) [5] [e] [5, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csNeg_dep P N self _ 10 2 [5, e] WE _ W hW env (D + 1 + (h + 1) * (12 * L + 14))
    (by
      intro s p b hs hp hb
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] =
          padN 10 [4, e, 1 + L, 1, 0, 8 + p, b] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qLeaf, csSum]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [4]
          [e, 1 + L, 1, 0, 8 + p, b] := by
        simp [InRange, InRangeL, denRoot, qLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW, hL]
        and_intros <;> first | omega | positivity
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [5])
        10 (lv0 10 [5, e] s 0 p b) 0 [4] (.v 1 :: outE (hD LE) (.c p) (.v (2 + 4)))
        [4] [e, 1 + L, 1, 0, 8 + p, b]
        (by
          rw [root_loc, hf0]
          simp [denRoot, qLeaf, csSum, walk, walkL, lv0, outE, hD, dotH, E.eval, padN, hL])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact ⟨this.1, this.2 ▸ q_dep H e he p b hp hb⟩)
  have := key p hp b hb
  simp only [csSumOut, List.cons_append, List.nil_append] at this
  omega
theorem qq_dep (e k p b : ℕ) (he : e < S) (hk : k < 2) (hp : p < 2) (hb : b < W) :
    dep P N self (padN 10 [6, e, k, p, b]) ≤ D + 15 + (h + 1) * (12 * L + 14) := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hL := DHypD.hL H
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] := by
    simp [InRange, InRangeL, denRoot, qqLeaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] = padN 10 [6, e, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qqLeaf]
  have key := blk_dep_proof P N self _ (DHypD.hP H) [6] [e, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hf4 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] =
      padN 10 [4, e, 1 + L, 1, 0, 8 + p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qLeaf, csSum]
  have hin4 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, qLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW, hL]
    and_intros <;> first | omega | positivity
  have hf5 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e, 1, 1, 0, 8 + p, b] =
      padN 10 [5, e, 1, 1, 0, 8 + p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, nqLeaf, csSum]
  have hin5 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e, 1, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, nqLeaf, csSum, csSumDims, E.eval, hS, hW]
    omega
  have r4 := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [6])
    10 (padN 10 [6, e, k, p, b]) 0 [4] (.v 1 :: outE (hD LE) (.v 3) (.v 4)) [4] [e, 1 + L, 1, 0, 8 + p, b]
    (by rw [root_loc, hf4]; simp [denRoot, qLeaf, csSum, walk, walkL, outE, hD, dotH, E.eval, padN, hL])
    hin4 (by rw [hf4]; simp [padN, lexLt])
  have r5 := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [6])
    10 (padN 10 [6, e, k, p, b]) 0 [5] (.v 1 :: outE (.c 1) (.v 3) (.v 4)) [5] [e, 1, 1, 0, 8 + p, b]
    (by rw [root_loc, hf5]; simp [denRoot, nqLeaf, csSum, walk, walkL, outE, E.eval, padN])
    hin5 (by rw [hf5]; simp [padN, lexLt])
  rw [hf4] at r4; rw [hf5] at r5
  have d4 := q_dep H e he p b hp hb
  have d5 := nq_dep H e he p b hp hb
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, r4.1])).trans ?_
    simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD, r4.2]; omega
  · refine (key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, r5.1])).trans ?_
    simp [bd, cpy, E.eval, List.getD_eq_getElem?_getD, r5.2]; omega
theorem den_dep_main (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    dep P N self (denOut e p b) ≤ D + (h + 4) * (12 * L + 14) := by
  have hS := DHypD.hS H
  have hW := DHypD.hW H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [7] [e] = some [7, e] := by
    simp [coords, coordsL, denRoot, biLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [7] = 2 := by
    simp [ldepth, ldepthL, denRoot, biLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (.c 1) WE).map (E.eval N [])) →
      InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [7] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, biLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P N self _ (DHypD.hP H) [7] [e] [7, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csSel_dep P N self _ 10 2 [7, e] (.c 1) WE _ _ _ 1 W (fun _ => rfl) hW env
    (D + 15 + (h + 1) * (12 * L + 14))
    (by
      intro s k p b hs hk hp hb _
      have hk2 : k < 2 := by simpa using hk
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, k + 1] = padN 10 [0, e, k + 1] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, k + 1] := by
        simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, hS]; omega
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [7])
        10 (lv0 10 [7, e] s k p b) 0 [0] [.v 1, .add (.v (2 + 2)) (.c 1)] [0] [e, k + 1]
        (by rw [root_loc, hf0]; simp [denRoot, auxLeaf, walk, walkL, lv0, E.eval, padN])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      have hd := aux_dep H e (k + 1) he (by omega)
      exact ⟨this.1, by rw [this.2]; omega⟩)
    (by
      intro s k p b hs hk hp hb _
      have hk2 : k < 2 := by simpa using hk
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] = padN 10 [6, e, k, p, b] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qqLeaf]
      have hin0 : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] := by
        simp [InRange, InRangeL, denRoot, qqLeaf, E.eval, hS, hW]; omega
      have := dn_loc_okD P N self _ (DHypD.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [7])
        10 (lv0 10 [7, e] s k p b) 0 [6] [.v 1, .v (2 + 2), .c p, .v (2 + 4)] [6] [e, k, p, b]
        (by rw [root_loc, hf0]; simp [denRoot, qqLeaf, walk, walkL, lv0, E.eval, padN])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact ⟨this.1, this.2 ▸ qq_dep H e k p b he hk2 hp hb⟩)
  have := key p hp b hb
  simp only [csSumOut, List.cons_append, List.nil_append] at this
  have e1 : denOut e p b = padN 10 [7, e, 1, 1, 0, 8 + p, b] := rfl
  rw [e1]; nlinarith
end D
theorem denHE_iter (N : ℕ) (σ : List ℕ) : ∀ j,
    (Nat.iterate (fun p : ℕ × ℕ =>
      ((E.lt (.pow2 (.v 0)) cubeE (.add (.v 0) (.c 1)) (.v 0)).eval N (p.1 :: p.2 :: σ), p.2 + 1)) j
      (0, 0)).1 = min j (Nat.clog 2 (N * (N * N)))
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', denHE_iter N σ j]
    simp only [E.eval, cubeE, List.getD_cons_zero]
    by_cases hj : j < Nat.clog 2 (N * (N * N))
    · have h1 : 2 ^ j < N * (N * N) := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hj
      rw [min_eq_left hj.le, if_pos h1]; omega
    · have h1 : ¬ 2 ^ (Nat.clog 2 (N * (N * N))) < N * (N * N) := by
        rw [not_lt]; exact Nat.le_pow_clog (by norm_num) _
      rw [min_eq_right (by omega), if_neg h1]; omega
theorem denHE_eval_proof (N : ℕ) (σ : List ℕ) : denHE.eval N σ = Nat.clog 2 (N * (N * N)) + 1 := by
  have h := denHE_iter N σ (N * (N * N))
  have hc : cubeE.eval N σ = N * (N * N) := by simp [cubeE, E.eval]
  have hm : min (N * (N * N)) (Nat.clog 2 (N * (N * N))) = Nat.clog 2 (N * (N * N)) :=
    min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  rw [hm, ← hc] at h
  simp only [denHE]
  rw [E.eval, E.eval, E.eval]; exact congrArg (· + 1) h
theorem den_out_inr_proof (N self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L : ℕ)
    (hS : ∀ σ, SE.eval N σ = S) (hh : ∀ σ, hE.eval N σ = h)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L)
    (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (denOut e p b)
      (((denRoot SE hE WE LE NbE rl sg mg dn).compile self).dimsN N) := by
  have hin : InRange N (denRoot SE hE WE LE NbE rl sg mg dn) [7] [e, 1, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, biLeaf, csSum, csSumDims, E.eval, hS, hW]
    omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [7] [e, 1, 1, 0, 8 + p, b] = denOut e p b := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, biLeaf, csSum, denOut]
  rw [← hf]; exact fidx_forall₂_proof _ self N _ _ hin
theorem cmax_loc (t : ℕ) (p : List ℕ) (d : List E) : BRef.cmax (.loc t p d) = p.foldr max 0 := rfl
theorem exprs_loc (t : ℕ) (p : List ℕ) (d : List E) : BRef.exprs (.loc t p d) = d := rfl
theorem den_cmax (SE hE WE LE NbE : E) (rl sg : E → BRef) (mg dn : E → E → BRef) (B : ℕ)
    (hB : 10 < B)
    (hcr : ∀ ee bb : E, BRef.cmax (rl ee) < B ∧ BRef.cmax (sg ee) < B ∧ BRef.cmax (mg ee bb) < B ∧
      BRef.cmax (dn ee bb) < B) :
    cmax (denRoot SE hE WE LE NbE rl sg mg dn) < B := by
  have a1 := hcr (.v 1) (.c 0)
  have a2 := hcr (.v 1) (.v 3)
  simp [cmax, cmaxL, denRoot, auxLeaf, den0Leaf, mag0Leaf, tTree, vLeaf, pdLeaf, qLeaf, nqLeaf,
    qqLeaf, biLeaf, csSum, csSumBody, faBody, dotS, negS, selS, cpy, bconst, BBody.cmax, cmax_loc]
  omega
theorem den_dims_maxv_proof (N B : ℕ) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h L : ℕ)
    (hS : SE.eval N [] = S) (hh : hE.eval N [] = h) (hL : LE.eval N [] = L) (hB : 10 < B)
    (hSB : SE.maxv N [] < B) (hS1 : S + 1 < B) (hhB : hE.maxv N [] < B) (hWB : WE.maxv N [] < B)
    (hLB : LE.maxv N [] < B) (hL2 : L + 2 < B) (h2 : 2 ^ h < B) (h2L : 2 ^ (L + 1) < B)
    (hcr : ∀ ee bb : E, BRef.cmax (rl ee) < B ∧ BRef.cmax (sg ee) < B ∧ BRef.cmax (mg ee bb) < B ∧
      BRef.cmax (dn ee bb) < B) :
    ∀ e ∈ ((denRoot SE hE WE LE NbE rl sg mg dn).compile self).dims, e.maxv N [] < B := by
  apply flatDims_maxv_lt_proof _ self N B (by omega) (den_cmax SE hE WE LE NbE rl sg mg dn B hB hcr)
  have hp1 : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpl : 2 ^ (1 + L) < B := by rw [add_comm]; exact h2L
  simp [dimExprs, dimExprsL, denRoot, auxLeaf, den0Leaf, mag0Leaf, tTree, vLeaf, pdLeaf, qLeaf, nqLeaf,
    qqLeaf, biLeaf, csSum, csSumDims, hD, dotH, E.maxv, E.eval, hS, hh, hL]
  omega
theorem den_exprs_maxv_proof (N B : ℕ) (σ : List ℕ) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (h L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B)
    (hh : hE.eval N σ = h) (hL : LE.eval N σ = L)
    (hSB : SE.maxv N σ < B) (hhB : hE.maxv N σ < B) (hWB : WE.maxv N σ < B)
    (hLB : LE.maxv N σ < B) (hL2 : L + 2 < B) (hNbB : NbE.maxv N σ < B) (h2 : 2 ^ h < B)
    (h2L : 2 ^ (L + 1) < B)
    (hcr : ∀ ee bb : E, BRef.cmax (rl ee) < B ∧ BRef.cmax (sg ee) < B ∧ BRef.cmax (mg ee bb) < B ∧
      BRef.cmax (dn ee bb) < B)
    (hrl : ∀ ee : E, ee.maxv N σ < B → ∀ e ∈ BRef.exprs (rl ee), e.maxv N σ < 2 * B + 2)
    (hsg : ∀ ee : E, ee.maxv N σ < B → ∀ e ∈ BRef.exprs (sg ee), e.maxv N σ < 2 * B + 2)
    (hmg : ∀ ee bb : E, ee.maxv N σ < B → bb.maxv N σ < B →
      ∀ e ∈ BRef.exprs (mg ee bb), e.maxv N σ < 2 * B + 2)
    (hdn : ∀ ee bb : E, ee.maxv N σ < B → bb.maxv N σ < B →
      ∀ e ∈ BRef.exprs (dn ee bb), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ ((denRoot SE hE WE LE NbE rl sg mg dn).compile self).body.exprs,
      e.maxv N σ < 2 * B + 2 := by
  have hv : ∀ i : ℕ, σ[i]?.getD 0 < B := by
    intro i
    rcases hi : σ[i]? with _ | a
    · simp only [Option.getD_none]; omega
    · simp only [Option.getD_some]; exact hσ a (List.mem_of_getElem? hi)
  have hvm : ∀ i, (E.v i).maxv N σ < B := by
    intro i; simp only [E.maxv, List.getD_eq_getElem?_getD]; exact hv i
  have v0 := hv 0
  have v1 := hv 1
  have v2 := hv 2
  have v3 := hv 3
  have v4 := hv 4
  have v5 := hv 5
  have v6 := hv 6
  have v7 := hv 7
  have v8 := hv 8
  have v9 := hv 9
  have hpL : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hp1 : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc0 : ∀ k : ℕ, (E.c k).maxv N σ = k := fun k => rfl
  have hD1 : (hD LE).maxv N σ < B := by simp [hD, dotH, E.maxv, E.eval, hL]; omega
  have hDe : (hD LE).eval N σ = 1 + L := by simp [hD, dotH, E.eval, hL]
  have hpD : 2 ^ (1 + L) < B := by rw [add_comm]; exact h2L
  apply compile_exprs_maxv_lt_proof _ self N (2 * B + 2) σ (fun i hi => by have := hσ i hi; omega)
    (by omega) (by have := den_cmax SE hE WE LE NbE rl sg mg dn B hB hcr; omega)
  intro path dims body hleaf
  rcases path with _ | ⟨c, q⟩
  · simp [leafAt, denRoot] at hleaf
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | c
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, auxLeaf] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, den0Leaf] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, mag0Leaf] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨c', q'⟩
    · simp [leafAt, leafAtL, denRoot, tTree] at hleaf
    rcases c' with _ | _ | c'
    · rcases q' with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, tTree, vLeaf] at hleaf
      obtain ⟨rfl, rfl⟩ := hleaf
      simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
      and_intros
      all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
    · rcases q' with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, tTree, pdLeaf, csSum] at hleaf
      obtain ⟨rfl, rfl⟩ := hleaf
      refine csSum_exprs_maxv N B σ 5 (hD LE) _ (1 + L) hσ hB hDe hD1 hpD ?_
      intro p hp
      simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
      and_intros
      all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
    · rcases q' with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, tTree] at hleaf
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, qLeaf, csSum] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    refine csSum_exprs_maxv N B σ 2 (hD LE) _ (1 + L) hσ hB hDe hD1 hpD ?_
    intro p hp
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, nqLeaf, csSum] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    refine csSum_exprs_maxv N B σ 2 (.c 1) _ 1 hσ hB rfl (by simp [E.maxv]; omega) (by omega) ?_
    intro p hp
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, qqLeaf] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · rcases q with _ | ⟨_, _⟩ <;> simp [leafAt, leafAtL, denRoot, biLeaf, csSum] at hleaf
    obtain ⟨rfl, rfl⟩ := hleaf
    refine csSum_exprs_maxv N B σ 2 (.c 1) _ 1 hσ hB rfl (by simp [E.maxv]; omega) (by omega) ?_
    intro p hp
    simp only [BBody.exprs, exprs_loc, cpy, bconst, outE, dotS, dotI, dotJ, dotQ, negS, selS,
      List.forall_mem_cons, List.forall_mem_append, List.cons_append, List.nil_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_const]
    and_intros
    all_goals first
      | omega
      | exact hrl _ (hvm 1)
      | exact hsg _ (hvm 1)
      | exact hdn _ _ (hvm 1) (hvm 3)
      | exact hmg _ _ (hvm 1) (hvm 3)
      | exact hdn _ _ (hvm 1) (by simp [E.maxv]; omega)
      | (simp [selE, hD, dotH, E.maxv, E.eval, hL, hh] <;> omega)
  · simp [leafAt, leafAtL, denRoot] at hleaf
theorem den_val_proof (P : Prog) (x : List Bool) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb : ℕ)
    (hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self))
    (hS : ∀ σ, SE.eval x.length σ = S) (hh : ∀ σ, hE.eval x.length σ = h)
    (hW : ∀ σ, WE.eval x.length σ = W) (hL : ∀ σ, LE.eval x.length σ = L)
    (hNb : ∀ σ, NbE.eval x.length σ = Nb)
    (h1 : 1 ≤ h) (hSh : S ≤ 2 ^ h) (hWL : W ≤ 2 ^ L) (hNbW : Nb ≤ W) (hNb1 : 1 ≤ Nb)
    (rlv sgv : ℕ → Bool) (mgv dnv : ℕ → ℕ)
    (hmgv : ∀ e < S, mgv e < 2 ^ Nb) (hdnv : ∀ e < S, dnv e < 2 ^ Nb)
    (hrl : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (rl ee) ∧ refV P x self ctx R σ (rl ee) = rlv (ee.eval x.length σ))
    (hsg : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (sg ee) ∧ refV P x self ctx R σ (sg ee) = sgv (ee.eval x.length σ))
    (hmg : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (mg ee bb) ∧
      refV P x self ctx R σ (mg ee bb) = (mgv (ee.eval x.length σ)).testBit (bb.eval x.length σ))
    (hdn : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (dn ee bb) ∧
      refV P x self ctx R σ (dn ee bb) = (dnv (ee.eval x.length σ)).testBit (bb.eval x.length σ))
    (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (denOut e p b)) W : ℤ) ≡ denTarget S rlv sgv mgv dnv e
      [ZMOD 2 ^ W] :=
  den_val_main ⟨hP, hS, hh, hW, hL, hNb, h1, hSh, hWL, hNbW, hNb1, hmgv, hdnv, hrl, hsg, hmg, hdn⟩ e he
theorem den_dep_proof (P : Prog) (N self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb : ℕ)
    (hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self))
    (hS : ∀ σ, SE.eval N σ = S) (hh : ∀ σ, hE.eval N σ = h)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hNb : ∀ σ, NbE.eval N σ = Nb)
    (h1 : 1 ≤ h) (hSh : S ≤ 2 ^ h) (hWL : W ≤ 2 ^ L) (hNbW : Nb ≤ W) (hNb1 : 1 ≤ Nb) (D : ℕ)
    (hrl : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (rl ee) ∧ refD P N self ctx R σ (rl ee) ≤ D)
    (hsg : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (sg ee) ∧ refD P N self ctx R σ (sg ee) ≤ D)
    (hmg : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (mg ee bb) ∧ refD P N self ctx R σ (mg ee bb) ≤ D)
    (hdn : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (dn ee bb) ∧ refD P N self ctx R σ (dn ee bb) ≤ D)
    (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    dep P N self (denOut e p b) ≤ D + (h + 4) * (12 * L + 14) :=
  den_dep_main ⟨hP, hS, hh, hW, hL, hNb, h1, hSh, hWL, hNbW, hNb1, hrl, hsg, hmg, hdn⟩ e p b he hp hb
end Den
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Den
open Blk CS
theorem den_val (P : Prog) (x : List Bool) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb : ℕ)
    (hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self))
    (hS : ∀ σ, SE.eval x.length σ = S) (hh : ∀ σ, hE.eval x.length σ = h)
    (hW : ∀ σ, WE.eval x.length σ = W) (hL : ∀ σ, LE.eval x.length σ = L)
    (hNb : ∀ σ, NbE.eval x.length σ = Nb)
    (h1 : 1 ≤ h) (hSh : S ≤ 2 ^ h) (hWL : W ≤ 2 ^ L) (hNbW : Nb ≤ W) (hNb1 : 1 ≤ Nb)
    (rlv sgv : ℕ → Bool) (mgv dnv : ℕ → ℕ)
    (hmgv : ∀ e < S, mgv e < 2 ^ Nb) (hdnv : ∀ e < S, dnv e < 2 ^ Nb)
    (hrl : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (rl ee) ∧ refV P x self ctx R σ (rl ee) = rlv (ee.eval x.length σ))
    (hsg : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (sg ee) ∧ refV P x self ctx R σ (sg ee) = sgv (ee.eval x.length σ))
    (hmg : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (mg ee bb) ∧
      refV P x self ctx R σ (mg ee bb) = (mgv (ee.eval x.length σ)).testBit (bb.eval x.length σ))
    (hdn : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (dn ee bb) ∧
      refV P x self ctx R σ (dn ee bb) = (dnv (ee.eval x.length σ)).testBit (bb.eval x.length σ))
    (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (denOut e p b)) W : ℤ) ≡ denTarget S rlv sgv mgv dnv e
      [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.Den.den_val_proof P x self SE hE WE LE NbE rl sg mg dn S h W L Nb hP hS hh hW hL hNb h1 hSh hWL hNbW hNb1 rlv sgv mgv dnv hmgv hdnv hrl hsg hmg hdn e he
theorem den_dep (P : Prog) (N self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb : ℕ)
    (hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self))
    (hS : ∀ σ, SE.eval N σ = S) (hh : ∀ σ, hE.eval N σ = h)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hNb : ∀ σ, NbE.eval N σ = Nb)
    (h1 : 1 ≤ h) (hSh : S ≤ 2 ^ h) (hWL : W ≤ 2 ^ L) (hNbW : Nb ≤ W) (hNb1 : 1 ≤ Nb) (D : ℕ)
    (hrl : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (rl ee) ∧ refD P N self ctx R σ (rl ee) ≤ D)
    (hsg : ∀ ctx R σ (ee : E), ee.eval N σ < S →
      ROk P N self ctx R σ (sg ee) ∧ refD P N self ctx R σ (sg ee) ≤ D)
    (hmg : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (mg ee bb) ∧ refD P N self ctx R σ (mg ee bb) ≤ D)
    (hdn : ∀ ctx R σ (ee bb : E), ee.eval N σ < S → bb.eval N σ < Nb →
      ROk P N self ctx R σ (dn ee bb) ∧ refD P N self ctx R σ (dn ee bb) ≤ D)
    (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    dep P N self (denOut e p b) ≤ D + (h + 4) * (12 * L + 14)  :=
  @CommutativeRankNC.Approximation.UC.Den.den_dep_proof P N self SE hE WE LE NbE rl sg mg dn S h W L Nb hP hS hh hW hL hNb h1 hSh hWL hNbW hNb1 D hrl hsg hmg hdn e p b he hp hb
theorem den_out_inr (N self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L : ℕ)
    (hS : ∀ σ, SE.eval N σ = S) (hh : ∀ σ, hE.eval N σ = h)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L)
    (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (denOut e p b)
      (((denRoot SE hE WE LE NbE rl sg mg dn).compile self).dimsN N)  :=
  @CommutativeRankNC.Approximation.UC.Den.den_out_inr_proof N self SE hE WE LE NbE rl sg mg dn S h W L hS hh hW hL e p b he hp hb
theorem den_dims_maxv (N B : ℕ) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h L : ℕ)
    (hS : SE.eval N [] = S) (hh : hE.eval N [] = h) (hL : LE.eval N [] = L) (hB : 10 < B)
    (hSB : SE.maxv N [] < B) (hS1 : S + 1 < B) (hhB : hE.maxv N [] < B) (hWB : WE.maxv N [] < B)
    (hLB : LE.maxv N [] < B) (hL2 : L + 2 < B) (h2 : 2 ^ h < B) (h2L : 2 ^ (L + 1) < B)
    (hcr : ∀ ee bb : E, BRef.cmax (rl ee) < B ∧ BRef.cmax (sg ee) < B ∧ BRef.cmax (mg ee bb) < B ∧
      BRef.cmax (dn ee bb) < B) :
    ∀ e ∈ ((denRoot SE hE WE LE NbE rl sg mg dn).compile self).dims, e.maxv N [] < B  :=
  @CommutativeRankNC.Approximation.UC.Den.den_dims_maxv_proof N B self SE hE WE LE NbE rl sg mg dn S h L hS hh hL hB hSB hS1 hhB hWB hLB hL2 h2 h2L hcr
theorem den_exprs_maxv (N B : ℕ) (σ : List ℕ) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (h L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B)
    (hh : hE.eval N σ = h) (hL : LE.eval N σ = L)
    (hSB : SE.maxv N σ < B) (hhB : hE.maxv N σ < B) (hWB : WE.maxv N σ < B)
    (hLB : LE.maxv N σ < B) (hL2 : L + 2 < B) (hNbB : NbE.maxv N σ < B) (h2 : 2 ^ h < B)
    (h2L : 2 ^ (L + 1) < B)
    (hcr : ∀ ee bb : E, BRef.cmax (rl ee) < B ∧ BRef.cmax (sg ee) < B ∧ BRef.cmax (mg ee bb) < B ∧
      BRef.cmax (dn ee bb) < B)
    (hrl : ∀ ee : E, ee.maxv N σ < B → ∀ e ∈ BRef.exprs (rl ee), e.maxv N σ < 2 * B + 2)
    (hsg : ∀ ee : E, ee.maxv N σ < B → ∀ e ∈ BRef.exprs (sg ee), e.maxv N σ < 2 * B + 2)
    (hmg : ∀ ee bb : E, ee.maxv N σ < B → bb.maxv N σ < B →
      ∀ e ∈ BRef.exprs (mg ee bb), e.maxv N σ < 2 * B + 2)
    (hdn : ∀ ee bb : E, ee.maxv N σ < B → bb.maxv N σ < B →
      ∀ e ∈ BRef.exprs (dn ee bb), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ ((denRoot SE hE WE LE NbE rl sg mg dn).compile self).body.exprs,
      e.maxv N σ < 2 * B + 2  :=
  @CommutativeRankNC.Approximation.UC.Den.den_exprs_maxv_proof N B σ self SE hE WE LE NbE rl sg mg dn h L hσ hB hh hL hSB hhB hWB hLB hL2 hNbB h2 h2L hcr hrl hsg hmg hdn
theorem denHE_eval (N : ℕ) (σ : List ℕ) : denHE.eval N σ = Nat.clog 2 (N * (N * N)) + 1  :=
  @CommutativeRankNC.Approximation.UC.Den.denHE_eval_proof N σ
end CommutativeRankNC.Approximation.UC.Den
end


