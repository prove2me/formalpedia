-- Prove2me | Definitions.hex_64.hex_7c.Def_CommutativeRankNC_Approximation_L3_RoundD
-- name    : CommutativeRankNC_Approximation_L3_RoundD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:05.966084+00:00
-- url     : https://prove2.me/theorems/647cdcad-7723-5feb-835b-790ee5143c30
-- title:
--   Boosting rounds as a circuit block (part 4): depth and range
-- statement:
--   Depth bound of the round component: every output element has depth at most $D$ plus $O\big((T+1)\,(G+1)(G+L+1)\big)$, where $T=O(\log N)$ is the number of rounds, $N\le 2^G$ and $W\le2^L$; together with the in-range facts of its output indices.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_86.hex_ee.Def_CommutativeRankNC_Approximation_L3_RoundC
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
section inputsD
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N slf D : ℕ}
theorem hdBI (hin : InputsD P N slf k BI MO NO D) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ei eu ev ep eb : E),
      ei.eval N σ < N → eu.eval N σ < N → ev.eval N σ < N → ep.eval N σ < 2 →
      eb.eval N σ < Z.Wfun k N →
      ROk P N slf ctx R σ (BI ei eu ev ep eb) ∧ refD P N slf ctx R σ (BI ei eu ev ep eb) ≤ D :=
  @InputsD.bi P N slf k BI MO NO D hin
theorem hdMO (hin : InputsD P N slf k BI MO NO D) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval N σ ≤ N →
      ROk P N slf ctx R σ (MO ej) ∧ refD P N slf ctx R σ (MO ej) ≤ D :=
  @InputsD.mo P N slf k BI MO NO D hin
theorem hdNO (hin : InputsD P N slf k BI MO NO D) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval N σ ≤ N →
      ROk P N slf ctx R σ (NO ej) ∧ refD P N slf ctx R σ (NO ej) ≤ D :=
  @InputsD.no P N slf k BI MO NO D hin
end inputsD
section dep1
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) {D : ℕ}
  (hin : InputsD P N self k BI MO NO D)
include hP hin in
theorem depFA (jj c i tm p b : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hi : i < N + 1) (htm : tm < 4)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    dep P N self (padN 16 [0, 0, jj, c, i, tm, p, b, hNc N, 0]) ≤ D + 1 + hNc N := by
  obtain ⟨c3, e⟩ := envFA hP jj c i tm p b hjj hc hi htm hp hb
  have key := tree_dep e (hNc N) (by simp) (D + 1) (by
    intro j _
    by_cases hj : j ≤ N
    · have hm := hdMO hin ((0, roundRoot k BI MO NO) :: c3) 16
        (padN 16 ([0, 0, jj, c, i, tm, p, b] ++ [0, j])) (.v (8 + 1)) (by simpa using hj)
      simp only [faS, BOk, bd, cpy]
      split_ifs
      · exact ⟨⟨hm.1, hm.1⟩, by have := hm.2; omega⟩
      · simp
    · have h0 := faBitE_big k N (padN 16 ([0, 0, jj, c, i, tm, p, b] ++ [0, j])) (.v 2) (.v 3) (.v 4)
        (.v 5) (.v 6) (.v 7) (.v (8 + 1)) (by simp; omega)
      simp only [faS, BOk, bd, ev_c, h0, Nat.lt_irrefl]; simp)
  simpa using key
include hP hin in
theorem depRL (jj c pol : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hpol : pol < 2) :
    dep P N self (padN 16 [0, 1, jj, c, pol, 2 * hNc N, 0]) ≤ D + 1 + 2 * hNc N := by
  obtain ⟨c3, e⟩ := envRL hP jj c pol hjj hc hpol
  have key := tree_dep e (2 * hNc N) (by simp [E.eval]) (D + 1) (by
    intro z _
    by_cases hf : 0 < (andE (isLt (E.div (.v (5 + 1)) (.pow2 hNE)) (.add .N (.c 1)))
        (andE (isLt (E.mod (.v (5 + 1)) (.pow2 hNE)) (.add .N (.c 1)))
        (isEq (.add (realE k (.v 2) (.v 3) (E.div (.v (5 + 1)) (.pow2 hNE))
          (E.mod (.v (5 + 1)) (.pow2 hNE))) (.v 4)) (.c 1)))).eval N
          (padN 16 ([0, 1, jj, c, pol] ++ [0, z]))
    · have hf' := hf
      have h1 : z / 2 ^ hNc N ≤ N := by
        by_contra hcon
        have hh : ¬ (z / 2 ^ Nat.clog 2 (N + 1) < N + 1) := by simp only [hNc] at hcon; omega
        simp [hh] at hf'
      have h2 : z % 2 ^ hNc N ≤ N := by
        by_contra hcon
        have hh : ¬ (z % 2 ^ Nat.clog 2 (N + 1) < N + 1) := by simp only [hNc] at hcon; omega
        simp [hh] at hf'
      have hm := hdMO hin ((0, roundRoot k BI MO NO) :: c3) 16
        (padN 16 ([0, 1, jj, c, pol] ++ [0, z])) (E.div (.v (5 + 1)) (.pow2 hNE)) (by simpa using h1)
      have hn := hdNO hin ((0, roundRoot k BI MO NO) :: c3) 16
        (padN 16 ([0, 1, jj, c, pol] ++ [0, z])) (E.mod (.v (5 + 1)) (.pow2 hNE)) (by simpa using h2)
      simp only [rlS, BOk, bd]
      split_ifs
      · exact ⟨⟨hm.1, hn.1⟩, by have := hm.2; have := hn.2; omega⟩
      · simp
    · simp only [rlS, BOk, bd]
      split_ifs
      · exact absurd ‹_› hf
      · simp)
  simpa using key
end dep1
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem and_le_of {p : Prop} {a b Y : ℕ} (h : p ∧ a = b) (hb : b ≤ Y) : p ∧ a ≤ Y :=
  ⟨h.1, h.2 ▸ hb⟩
def candIdx (k N r c i p b : ℕ) : List ℕ := [1, r, 1, c, i, 2 + 1 + Lc k N, 1, 0, 8 + p, b]
section dep2
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) {D : ℕ}
  (hin : InputsD P N self k BI MO NO D)
include hP in
theorem depFB (r i tm p b : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1)
    (htm : tm < 4) (hp : p < 2) (hb : b < Z.Wfun k N) (X : ℕ)
    (hst : 0 < r → ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (stIdx k N (r - 1) i p b)) ≤ X) :
    dep P N self (padN 16 [1, r, 0, i, tm, p, b]) ≤ X + 1 := by
  obtain ⟨c3, e⟩ := envFB (N := N) hP r i tm hr hi htm
  have hd : List.Forall₂ (· < ·) [p, b] ((csDims (wE k)).map (E.eval N [])) := by
    simp [csDims, hp, hb]
  have hok : r ≠ 0 → tm < 2 →
      ROk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1] ++ [r, 0, i, tm, p, b]))
        (rST k (.sub (.v 1) (.c 1)) (.lt (.v 4) (.c 1) (.v 3) .N) (.v 5) (.v 6)) ∧
      refD P N self (rctx k BI MO NO c3) 16 (padN 16 ([1] ++ [r, 0, i, tm, p, b]))
        (rST k (.sub (.v 1) (.c 1)) (.lt (.v 4) (.c 1) (.v 3) .N) (.v 5) (.v 6)) ≤ X := by
    intro hr0 htm2
    have := ref_dep P N self (rctx k BI MO NO c3) 16 1 [1] [r, 0, i, tm, p, b] (rndBlk k BI) rfl
      (ctxFind_rctx1 k BI MO NO c3) [8] [.sub (.v 1) (.c 1), .lt (.v 4) (.c 1) (.v 3) .N, hKE k, .c 1,
        .c 0, .add (.c 8) (.v 5), .v 6]
      [r - 1, 8, (if tm = 0 then i else N), hKc k N, 1, 0, 8 + p, b]
      (by
        simp only [rndBlk, walk, walkL, stLeaf, csSum, List.map, ev_sub, ev_lt, ev_c, ev_N, ev_add,
          eval_hKE, List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
          List.getD_cons_zero]
        by_cases h0 : tm = 0 <;> simp [h0])
      (by
        have := inrST hP (r - 1) (if tm = 0 then i else N) p b (by omega)
          (by split_ifs <;> omega) hp hb
        simpa using this)
      (by simp [lexS]; omega)
    refine and_le_of this ?_
    have := hst (by omega) (if tm = 0 then i else N) p b (by split_ifs <;> omega) hp hb
    simpa [stIdx] using this
  rw [show [1, r, 0, i, tm, p, b] = [1, r, 0, i, tm] ++ [p, b] from rfl]
  by_cases htm2 : tm < 2
  · by_cases hr0 : r = 0
    · have hB : BOk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
          (fbBody k) := by
        simp [fbBody, BOk, htm2, hr0]
      refine le_trans (e.hdep [p, b] hd hB) ?_
      simp [fbBody, bd, htm2, hr0]
    · obtain ⟨h1, h2⟩ := hok hr0 htm2
      have hr1 : ¬ r < 1 := by omega
      have hB : BOk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
          (fbBody k) := by
        simp only [fbBody, BOk, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, if_pos htm2, if_neg hr1]
        exact ⟨h1, h1⟩
      refine le_trans (e.hdep [p, b] hd hB) ?_
      simp only [fbBody, bd, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, if_pos htm2, if_neg hr1]
      simp only [List.cons_append, List.nil_append] at h2
      omega
  · have hB : BOk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
        (fbBody k) := by
      simp only [fbBody, BOk, bconst, ev_c, eval_v_padN, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, if_neg htm2]
      split_ifs <;> simp
    refine le_trans (e.hdep [p, b] hd hB) ?_
    simp only [fbBody, bd, bconst, ev_c, eval_v_padN, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, if_neg htm2]
    split_ifs <;> simp
include hP hin in
theorem depCAND (r c i : ℕ) (hr : r < roundSchedule k N + 1)
    (hc : c < numK k N) (hi : i < N + 1) (Y : ℕ) (hA : D + 1 + hNc N ≤ Y)
    (hfb : ∀ i tm p b, i < N + 1 → tm < 4 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 [1, r, 0, i, tm, p, b]) ≤ Y) :
    ∀ p < 2, ∀ b < Z.Wfun k N,
      dep P N self (padN 16 (candIdx k N r c i p b)) ≤ Y + 1 + 12 * (2 + 1 + Lc k N) := by
  obtain ⟨c3, e⟩ := envCAND (N := N) hP r c i hr hc hi
  have key := csDot_dep P N self (rctx k BI MO NO c3) 16 5 [1, r, 1, c, i] (.c 2) (lE k) (wE k)
    (fun _ => .c 1) (fun tm p b => rFA (.lt (.v 1) (.c 1) (.c 0) (.c 1)) (.v 3) (.v 4) tm p b)
    (fun tm q b => rFB (.v 4) tm q b) 2 (Lc k N) (Z.Wfun k N) (by simp) (by simp)
    (by simp) e Y
    (by
      intro s kk p b hs hkk hp hb hkb _
      have htm : kk / (2 * 2 ^ Lc k N) < 4 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_split] at hkk; exact hkk
      have := ref_dep P N self (rctx k BI MO NO c3) 16 0 [] [1, r, 1, c, i, 0, s, kk, 8 + p, b]
        (roundRoot k BI MO NO) rfl (ctxFind_rctx0 k BI MO NO c3) [0, 0]
        [.lt (.v 1) (.c 1) (.c 0) (.c 1), .v 3, .v 4, dotI (lE k) (.v (5 + 2)), .c p,
          dotJ (lE k) (.v (5 + 2)), hNE, .c 0]
        [0, 0, (if r < 1 then 0 else 1), c, i, kk / (2 * 2 ^ Lc k N), p,
          kk % 2 ^ Lc k N, hNc N, 0]
        (by
          simp only [roundRoot, tabBlk, walk, walkL, faLeaf, tree, List.map, ev_lt, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hNE, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero]
          )
        (by
          have := inrFA (N := N) hP (if r < 1 then 0 else 1) c i (kk / (2 * 2 ^ Lc k N))
            p (kk % 2 ^ Lc k N) (by split_ifs <;> omega) hc hi htm hp (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := depFA hP hin (if r < 1 then 0 else 1) c i (kk / (2 * 2 ^ Lc k N))
            p (kk % 2 ^ Lc k N) (by split_ifs <;> omega) hc hi htm hp (by omega)
      simp only [lv0, rFA, List.nil_append] at this ⊢
      exact and_le_of this (by omega))
    (by
      intro s kk p b hs hkk hp hb hkb _
      have htm : kk / (2 * 2 ^ Lc k N) < 4 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_split] at hkk; exact hkk
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [1, c, i, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [0]
        [.v 4, dotI (lE k) (.v (5 + 2)), dotQ (lE k) (.v (5 + 2)), .sub (.v (5 + 4)) (dotJ (lE k) (.v (5 + 2)))]
        [0, i, kk / (2 * 2 ^ Lc k N), kk / 2 ^ Lc k N % 2, b - kk % 2 ^ Lc k N]
        (by
          simp only [rndBody, walk, walkL, fbLeaf, List.map, ev_sub, eval_dotI, eval_dotQ,
            eval_dotJ, eval_lE, List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero]
          simp)
        (by
          have := inrFB (N := N) hP r i (kk / (2 * 2 ^ Lc k N))
            (kk / 2 ^ Lc k N % 2) (b - kk % 2 ^ Lc k N) hr hi htm
            (Nat.mod_lt _ (by norm_num)) (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := hfb i (kk / (2 * 2 ^ Lc k N)) (kk / 2 ^ Lc k N % 2) (b - kk % 2 ^ Lc k N) hi htm
        (Nat.mod_lt _ (by norm_num)) (by omega)
      simp only [lv0, rFB, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this hb')
  intro p hp b hb
  have := key p hp b hb
  simpa [candIdx, csSumOut] using this
include hP hin in
theorem depZM (r c u v : ℕ) (hr : r < roundSchedule k N + 1)
    (hc : c < numK k N) (hu : u < N) (hv : v < N) (Y : ℕ) (hDY : D ≤ Y)
    (hcand : ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (candIdx k N r c i p b)) ≤ Y) :
    ∀ p < 2, ∀ b < Z.Wfun k N,
      dep P N self (padN 16 (zmIdx k N r c u v p b)) ≤ Y + 1 + 12 * (hNc N + 1 + Lc k N) := by
  obtain ⟨c3, e⟩ := envZM (N := N) hP r c u v hr hc hu hv
  have key := csDot_dep P N self (rctx k BI MO NO c3) 16 6 [1, r, 2, c, u, v] hNE (lE k) (wE k)
    (fun i => isLt i .N) (fun i p b => rCAND k (.v 3) i p b)
    (fun i q b => BI i (.v 4) (.v 5) q b) (hNc N) (Lc k N) (Z.Wfun k N)
    (by simp) (by simp) (by simp) e Y
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [2, c, u, v, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [1]
        [.v 3, dotI (lE k) (.v (6 + 2)), hCand k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (6 + 2))]
        [1, c, kk / (2 * 2 ^ Lc k N), 2 + 1 + Lc k N, 1, 0, 8 + p, kk % 2 ^ Lc k N]
        (by
          simp only [rndBody, walk, walkL, candLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hCand, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrCAND (N := N) hP r c (kk / (2 * 2 ^ Lc k N)) p
            (kk % 2 ^ Lc k N) hr hc (by omega) hp (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := hcand (kk / (2 * 2 ^ Lc k N)) p (kk % 2 ^ Lc k N) (by omega) hp (by omega)
      simp only [lv0, rCAND, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [candIdx] using hb'))
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := hdBI hin (rctx k BI MO NO c3) 16 (lv0 16 [1, r, 2, c, u, v] s kk p b)
        (dotI (lE k) (.v (6 + 2))) (.v 4) (.v 5) (dotQ (lE k) (.v (6 + 2)))
        (.sub (.v (6 + 4)) (dotJ (lE k) (.v (6 + 2))))
      simp only [lv0, ev_sub, eval_dotI, eval_dotQ, eval_dotJ, eval_lE, List.cons_append,
        List.nil_append, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      have h := this hmk' hu hv (Nat.mod_lt _ (by norm_num)) (by omega)
      exact ⟨h.1, le_trans h.2 hDY⟩)
  intro p hp b hb
  have := key p hp b hb
  simpa [zmIdx, csSumOut] using this
include hP in
theorem depGR (r c u w : ℕ) (hr : r < roundSchedule k N + 1)
    (hc : c < numK k N) (hu : u < N) (hw : w < N) (Y : ℕ)
    (hzm : ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (zmIdx k N r c u v p b)) ≤ Y) :
    ∀ p < 2, ∀ b < Z.Wfun k N,
      dep P N self (padN 16 (grIdx k N r c u w p b)) ≤ Y + 1 + 12 * (hNc N + 1 + Lc k N) := by
  obtain ⟨c3, e⟩ := envGR (N := N) hP r c u w hr hc hu hw
  have key := csDot_dep P N self (rctx k BI MO NO c3) 16 6 [1, r, 3, c, u, w] hNE (lE k) (wE k)
    (fun v => isLt v .N) (fun v p b => rZM k (.v 3) v (.v 4) p b)
    (fun v q b => rZM k (.v 3) v (.v 5) q b) (hNc N) (Lc k N) (Z.Wfun k N)
    (by simp) (by simp) (by simp) e Y
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [3, c, u, w, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [2]
        [.v 3, dotI (lE k) (.v (6 + 2)), .v 4, hZ k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (6 + 2))]
        [2, c, kk / (2 * 2 ^ Lc k N), u, hNc N + 1 + Lc k N, 1, 0, 8 + p, kk % 2 ^ Lc k N]
        (by
          simp only [rndBody, walk, walkL, zmLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hZ, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrZM (N := N) hP r c (kk / (2 * 2 ^ Lc k N)) u p
            (kk % 2 ^ Lc k N) hr hc hmk' hu hp (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := hzm (kk / (2 * 2 ^ Lc k N)) u p (kk % 2 ^ Lc k N) hmk' hu hp (by omega)
      simp only [lv0, rZM, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [zmIdx] using hb'))
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [3, c, u, w, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [2]
        [.v 3, dotI (lE k) (.v (6 + 2)), .v 5, hZ k, .c 1, .c 0, .add (.c 8) (dotQ (lE k) (.v (6 + 2))),
          .sub (.v (6 + 4)) (dotJ (lE k) (.v (6 + 2)))]
        [2, c, kk / (2 * 2 ^ Lc k N), w, hNc N + 1 + Lc k N, 1, 0,
          8 + kk / 2 ^ Lc k N % 2, b - kk % 2 ^ Lc k N]
        (by
          simp only [rndBody, walk, walkL, zmLeaf, csSum, List.map, ev_add, ev_c, ev_sub, eval_dotI,
            eval_dotJ, eval_dotQ, eval_lE, eval_hZ, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrZM (N := N) hP r c (kk / (2 * 2 ^ Lc k N)) w
            (kk / 2 ^ Lc k N % 2) (b - kk % 2 ^ Lc k N) hr hc hmk' hw
            (Nat.mod_lt _ (by norm_num)) (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := hzm (kk / (2 * 2 ^ Lc k N)) w (kk / 2 ^ Lc k N % 2) (b - kk % 2 ^ Lc k N) hmk' hw
        (Nat.mod_lt _ (by norm_num)) (by omega)
      simp only [lv0, rZM, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [zmIdx] using hb'))
  intro p hp b hb
  have := key p hp b hb
  simpa [grIdx, csSumOut] using this
include hP in
theorem depNZ (r c : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (Y : ℕ)
    (hgr : ∀ u w p b, u < N → w < N → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (grIdx k N r c u w p b)) ≤ Y) (d : ℕ) (hd : d ≤ N) :
    dep P N self (padN 16 (nzIdxR k N r c d)) ≤
      Y + 64 * (hNc N + 1) * (hNc N + Lc k N + 1) := by
  have env := envBK (N := N) hP r c hr hc
  have key := (berk_dep P N self _ 16 4 [1, r, 4, c] .N hNE (lE k) (wE k)
    (fun u w p b => rGR k (.v 3) u w p b) N (hNc N) (Lc k N) (Z.Wfun k N)
    (by simp) (by simp) (by simp) (by simp) (by have := N_le_hN N; omega)
    (W_le_L k N) env Y
    (by
      intro ctx2 rest eu ev ep eb h1 h2 h3 h4
      have hc2 : ctxFind ([(0, roundRoot k BI MO NO), (1, rndBlk k BI), (2, rndBody k BI),
          (3, .loop (kE k) (bkBlk k))] ++ ctx2) 2 = some (rndBody k BI) := by simp [ctxFind]
      have := ref_dep P N self _ 16 2 [1, r] ([4, c] ++ rest) (rndBody k BI) rfl hc2 [3]
        [.v 3, eu, ev, hZ k, .c 1, .c 0, .add (.c 8) ep, eb]
        [3, c, eu.eval N (padN 16 ([1, r, 4, c] ++ rest)),
          ev.eval N (padN 16 ([1, r, 4, c] ++ rest)), hNc N + 1 + Lc k N, 1, 0,
          8 + ep.eval N (padN 16 ([1, r, 4, c] ++ rest)),
          eb.eval N (padN 16 ([1, r, 4, c] ++ rest))]
        (by
          simp only [rndBody, walk, walkL, grLeaf, csSum, List.map, ev_add, ev_c, eval_hZ,
            List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by
          have := inrGR (N := N) hP r c _ _ _ _ hr hc h1 h2 h3 h4
          simpa using this)
        (by simp [lexS])
      have hb' := hgr _ _ _ _ h1 h2 h3 h4
      simp only [rGR, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [grIdx] using hb'))).2 (W_pos k N) d hd
  simpa [nzIdx, nzIdxR] using key
include hP in
theorem depNZ2 (r c d sl : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N)
    (hd : d < N + 1) (hsl : sl < 2) (Y : ℕ)
    (hnz : dep P N self (padN 16 (nzIdxR k N r c d)) ≤ Y) :
    dep P N self (padN 16 [1, r, 5, c, d, sl]) ≤ Y + 1 := by
  obtain ⟨c3, e⟩ := envNZ2 (N := N) hP r c d hr hc hd
  have rr := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [5, c, d, sl] (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [4, 6]
    [.v 3, .v 4, .add (.mul (.c 2) (lE k)) (.c 1), .c 3, .sub (wE k) (.c 1)]
    [4, c, 6, d, 2 * Lc k N + 1, 3, Z.Wfun k N - 1]
    (by
      simp only [rndBody, walk, walkL, bkBlk, berk, binLeaf, csBin, List.map, ev_add, ev_c, ev_mul,
        ev_sub, eval_lE, eval_wE, List.cons_append, List.nil_append, eval_v_padN,
        List.getD_cons_succ, List.getD_cons_zero])
    (by
      have := inrNZ (N := N) hP r c d hr hc (by omega)
      simpa using this)
    (by simp [lexS])
  simp only [List.cons_append, List.nil_append] at rr
  have hd' : List.Forall₂ (· < ·) [sl] ([E.c 2].map (E.eval N [])) := by simp [hsl]
  have hnz' : refD P N self (rctx k BI MO NO c3) 16 (padN 16 [1, r, 5, c, d, sl])
      (rNZ k (.v 3) (.v 4)) ≤ Y := by
    simp only [rNZ]; rw [rr.2]; simpa [nzIdxR] using hnz
  have hok : ROk P N self (rctx k BI MO NO c3) 16 (padN 16 [1, r, 5, c, d, sl]) (rNZ k (.v 3) (.v 4)) :=
    by simpa only [rNZ] using rr.1
  rw [show [1, r, 5, c, d, sl] = [1, r, 5, c, d] ++ [sl] from rfl]
  have hB : BOk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 5, c, d] ++ [sl]))
      (.ite (.v 5) (.c 1) (cpy (rNZ k (.v 3) (.v 4))) (.not (rNZ k (.v 3) (.v 4)))) := by
    simp only [BOk, cpy]
    split_ifs
    · exact ⟨hok, hok⟩
    · exact hok
  refine le_trans (e.hdep [sl] hd' hB) ?_
  simp only [bd, cpy]
  split_ifs <;> simp only [List.cons_append, List.nil_append] <;> omega
end dep2
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
section dep3
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) {D : ℕ}
  (hin : InputsD P N self k BI MO NO D)
include hP in
theorem nz2_refD (r a d sl : ℕ) (c3 : List (ℕ × Block)) (rest : List ℕ)
    (hr : r < roundSchedule k N + 1) (ha : a < numK k N) (hd : d < N + 1)
    (hsl : sl < 2) (hlex : lexS [5, a, d, sl] rest) (ea ed esl : E)
    (h1 : ea.eval N (padN 16 ([1, r] ++ rest)) = a)
    (h2 : ed.eval N (padN 16 ([1, r] ++ rest)) = d)
    (h3 : esl.eval N (padN 16 ([1, r] ++ rest)) = sl) :
    ROk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rNZ2 ea ed esl) ∧
    refD P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rNZ2 ea ed esl) =
      dep P N self (padN 16 [1, r, 5, a, d, sl]) := by
  have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] rest (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [5] [ea, ed, esl] [5, a, d, sl]
    (by simp only [rndBody, walk, walkL, nz2Leaf, List.map, h1, h2, h3, ev_c])
    (by simpa using inrNZ2 (N := N) hP r a d sl hr ha hd hsl) hlex
  simpa [rNZ2] using this
include hP in
theorem depCMP (r a b kd : ℕ) (hr : r < roundSchedule k N + 1) (ha : a < numK k N)
    (hb : b < numK k N) (hkd : kd < 2) (Y : ℕ)
    (hnz2 : ∀ c d sl, c < numK k N → d < N + 1 → sl < 2 →
      dep P N self (padN 16 [1, r, 5, c, d, sl]) ≤ Y) :
    dep P N self (padN 16 [1, r, 6, a, b, kd, hNc N, 0]) ≤ Y + 1 + hNc N := by
  obtain ⟨c3, e⟩ := envCMP (N := N) hP r a b kd hr ha hb hkd
  have key := tree_dep e (hNc N) (by simp) (Y + 1) (by
    intro d _
    by_cases hd : d < N + 1
    · have ra := fun sl (hsl : sl < 2) => nz2_refD hP r a d sl c3 [6, a, b, kd, 0, d] hr ha hd hsl
        (by simp [lexS]) (.v 3) (.v (6 + 1)) (.c sl) (by simp) (by simp) rfl
      have rb := fun sl (hsl : sl < 2) => nz2_refD hP r b d sl c3 [6, a, b, kd, 0, d] hr hb hd hsl
        (by simp [lexS]) (.v 4) (.v (6 + 1)) (.c sl) (by simp) (by simp) rfl
      simp only [List.cons_append, List.nil_append] at ra rb
      have ya := fun sl (hsl : sl < 2) => hnz2 a d sl ha hd hsl
      have yb := fun sl (hsl : sl < 2) => hnz2 b d sl hb hd hsl
      have hd' : (E.v (6 + 1)).eval N (padN 16 [1, r, 6, a, b, kd, 0, d]) <
          (E.add .N (.c 1)).eval N (padN 16 [1, r, 6, a, b, kd, 0, d]) := by simp; omega
      simp only [cmpS, List.cons_append, List.nil_append, BOk, bd]
      rw [if_pos hd', if_pos hd']
      split_ifs
      · refine ⟨⟨(ra 1 (by norm_num)).1, (rb 0 (by norm_num)).1⟩, ?_⟩
        rw [(ra 1 (by norm_num)).2, (rb 0 (by norm_num)).2]
        have := ya 1 (by norm_num); have := yb 0 (by norm_num); omega
      · refine ⟨⟨(rb 1 (by norm_num)).1, (ra 0 (by norm_num)).1⟩, ?_⟩
        rw [(rb 1 (by norm_num)).2, (ra 0 (by norm_num)).2]
        have := ya 0 (by norm_num); have := yb 1 (by norm_num); omega
    · have hd' : ¬ (E.v (6 + 1)).eval N (padN 16 [1, r, 6, a, b, kd, 0, d]) <
          (E.add .N (.c 1)).eval N (padN 16 [1, r, 6, a, b, kd, 0, d]) := by simp; omega
      simp only [cmpS, List.cons_append, List.nil_append, BOk, bd]
      rw [if_neg hd', if_neg hd']
      split_ifs <;> simp)
  simpa using key
include hP hin in
theorem rl_refD (r c' pol : ℕ) (c3 : List (ℕ × Block))
    (rest : List ℕ) (hc : c' < numK k N) (hpol : pol < 2)
    (hlex' : lexS [0, 1, (if r < 1 then 0 else 1), c', pol, 2 * hNc N, 0] rest)
    (ec : E) (h1 : ec.eval N (padN 16 rest) = c')
    (hr1 : (E.v 1).eval N (padN 16 rest) = r) :
    ROk P N self (rctx k BI MO NO c3) 16 (padN 16 rest)
      (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) ec (.c pol)) ∧
    refD P N self (rctx k BI MO NO c3) 16 (padN 16 rest)
      (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) ec (.c pol)) ≤ D + 1 + 2 * hNc N := by
  unfold rRL
  have := ref_dep P N self (rctx k BI MO NO c3) 16 0 [] rest (roundRoot k BI MO NO) rfl
    (ctxFind_rctx0 k BI MO NO c3) [0, 1]
    [E.lt (.v 1) (.c 1) (.c 0) (.c 1), ec, .c pol, .mul (.c 2) hNE, .c 0]
    [0, 1, (if r < 1 then 0 else 1), c', pol, 2 * hNc N, 0]
    (by
      simp only [roundRoot, tabBlk, walk, walkL, rlLeaf, tree, List.map, ev_lt, ev_c, ev_mul,
        eval_hNE, List.nil_append, h1, hr1])
    (by
      simpa using inrRL (N := N) hP (if r < 1 then 0 else 1) c' pol (by split_ifs <;> omega)
        hc hpol)
    hlex'
  simp only [List.nil_append] at this
  exact and_le_of this (depRL hP hin _ c' pol (by split_ifs <;> omega) hc hpol)
include hP in
theorem cmp_refD (r a b kd : ℕ) (c3 : List (ℕ × Block)) (rest : List ℕ)
    (hr : r < roundSchedule k N + 1) (ha : a < numK k N) (hb : b < numK k N)
    (hkd : kd < 2) (hlex : lexS [6, a, b, kd, hNc N, 0] rest) (ea eb ekd : E)
    (h1 : ea.eval N (padN 16 ([1, r] ++ rest)) = a)
    (h2 : eb.eval N (padN 16 ([1, r] ++ rest)) = b)
    (h3 : ekd.eval N (padN 16 ([1, r] ++ rest)) = kd) :
    ROk P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rCMP ea eb ekd) ∧
    refD P N self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rCMP ea eb ekd) =
      dep P N self (padN 16 [1, r, 6, a, b, kd, hNc N, 0]) := by
  have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] rest (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [6] [ea, eb, ekd, hNE, .c 0] [6, a, b, kd, hNc N, 0]
    (by simp only [rndBody, walk, walkL, cmpLeaf, tree, List.map, h1, h2, h3, ev_c, eval_hNE])
    (by simpa using inrCMP (N := N) hP r a b kd hr ha hb hkd) hlex
  simpa [rCMP] using this
include hP hin in
theorem depSEL (r c : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (Y : ℕ)
    (hA : D + 1 + 2 * hNc N ≤ Y)
    (hcmp : ∀ a b kd, a < numK k N → b < numK k N → kd < 2 →
      dep P N self (padN 16 [1, r, 6, a, b, kd, hNc N, 0]) ≤ Y) :
    dep P N self (padN 16 [1, r, 7, c, hKc k N, 0]) ≤ Y + 1 + hKc k N := by
  obtain ⟨c3, e⟩ := envSEL (N := N) hP r c hr hc
  have key := tree_dep e (hKc k N) (by simp) (Y + 1) (by
    intro c' _
    have e1 : (E.v (4 + 1)).eval N (padN 16 ([1, r, 7, c] ++ [0, c'])) = c' := by simp
    have e3 : (E.v 3).eval N (padN 16 ([1, r, 7, c] ++ [0, c'])) = c := by simp
    have e4 : (E.add (.v 3) (.c 1)).eval N (padN 16 ([1, r, 7, c] ++ [0, c'])) = c + 1 := by
      simp
    have e5 : (kE k).eval N (padN 16 ([1, r, 7, c] ++ [0, c'])) = numK k N := by simp
    have hr1 : (E.v 1).eval N (padN 16 ([1, r, 7, c] ++ [0, c'])) = r := by simp
    simp only [selSg, BOk, bd, e1, e3, e4, e5]
    by_cases h1 : c' < c
    · rw [if_pos h1, if_pos h1]
      have ra := rl_refD hP hin r c' 1 c3 ([1, r, 7, c] ++ [0, c']) (by omega) (by norm_num)
        (by simp [lexS]) (.v (4 + 1)) e1 hr1
      have rc := cmp_refD hP r c' c 0 c3 [7, c, 0, c'] hr (by omega) hc (by norm_num)
        (by simp [lexS]) (.v (4 + 1)) (.v 3) (.c 0) (by simpa using e1) (by simpa using e3) rfl
      have := hcmp c' c 0 (by omega) hc (by norm_num)
      simp only [List.cons_append, List.nil_append] at ra rc ⊢
      refine ⟨⟨ra.1, rc.1⟩, ?_⟩
      rw [rc.2]; have := ra.2; omega
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : c' < c + 1
      · rw [if_pos h2, if_pos h2]
        have h3 : c' = c := by omega
        have ra := rl_refD hP hin r c 0 c3 ([1, r, 7, c] ++ [0, c']) hc (by norm_num)
          (by simp [lexS]) (.v 3) e3 hr1
        simp only [cpy, BOk, bd, List.cons_append, List.nil_append] at ra ⊢
        refine ⟨⟨ra.1, ra.1⟩, ?_⟩
        have := ra.2; omega
      · rw [if_neg h2, if_neg h2]
        by_cases h4 : c' < numK k N
        · rw [if_pos h4, if_pos h4]
          have ra := rl_refD hP hin r c' 1 c3 ([1, r, 7, c] ++ [0, c']) h4 (by norm_num)
            (by simp [lexS]) (.v (4 + 1)) e1 hr1
          have rc := cmp_refD hP r c c' 1 c3 [7, c, 0, c'] hr hc h4 (by norm_num)
            (by simp [lexS]) (.v 3) (.v (4 + 1)) (.c 1) (by simpa using e3) (by simpa using e1) rfl
          have := hcmp c c' 1 hc h4 (by norm_num)
          simp only [List.cons_append, List.nil_append] at ra rc ⊢
          refine ⟨⟨ra.1, rc.1⟩, ?_⟩
          rw [rc.2]; have := ra.2; omega
        · rw [if_neg h4, if_neg h4]
          simp)
  simpa using key
include hP in
theorem depST (r i : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1) (Y : ℕ)
    (hsel : ∀ c, c < numK k N → dep P N self (padN 16 [1, r, 7, c, hKc k N, 0]) ≤ Y)
    (hcand : ∀ c i p b, c < numK k N → i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (candIdx k N r c i p b)) ≤ Y) :
    ∀ p < 2, ∀ b < Z.Wfun k N,
      dep P N self (padN 16 (stIdx k N r i p b)) ≤ Y + 1 + 12 * hKc k N := by
  obtain ⟨c3, e⟩ := envST (N := N) hP r i hr hi
  have key := csSel_dep P N self (rctx k BI MO NO c3) 16 4 [1, r, 8, i] (hKE k) (wE k)
    (fun c => isLt c (kE k)) (fun c => rSEL k c) (fun c p b => rCAND k c (.v 3) p b)
    (hKc k N) (Z.Wfun k N) (by simp) (by simp) e Y
    (by
      intro s c p b hs hc hp hb hm
      have hm' : c < numK k N := by
        by_contra hcon
        simp [lv0, hcon] at hm
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [8, i, 0, s, c, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [7] [.v (4 + 2), hKE k, .c 0]
        [7, c, hKc k N, 0]
        (by
          simp only [rndBody, walk, walkL, selLeaf, tree, List.map, ev_c, eval_hKE,
            List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by simpa using inrSEL (N := N) hP r c hr hm')
        (by simp [lexS])
      simp only [lv0, rSEL, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (hsel c hm'))
    (by
      intro s c p b hs hc hp hb hm
      have hm' : c < numK k N := by
        by_contra hcon
        simp [lv0, hcon] at hm
      have := ref_dep P N self (rctx k BI MO NO c3) 16 2 [1, r] [8, i, 0, s, c, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [1]
        [.v (4 + 2), .v 3, hCand k, .c 1, .c 0, .add (.c 8) (.c p), .v (4 + 4)]
        [1, c, i, 2 + 1 + Lc k N, 1, 0, 8 + p, b]
        (by
          simp only [rndBody, walk, walkL, candLeaf, csSum, List.map, ev_c, ev_add, eval_hCand,
            List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by simpa using inrCAND (N := N) hP r c i p b hr hm' hi hp hb)
        (by simp [lexS])
      simp only [lv0, rCAND, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [candIdx] using hcand c i p b hm' hi hp hb))
  intro p hp b hb
  have := key p hp b hb
  simpa [stIdx, csSumOut] using this
end dep3
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
def dDelta (k N : ℕ) : ℕ := 1 + (1 + 12 * (2 + 1 + Lc k N)) + 2 * (1 + 12 * (hNc N + 1 + Lc k N)) +
  64 * (hNc N + 1) * (hNc N + Lc k N + 1) + 1 + (1 + hNc N) + (1 + hKc k N) + (1 + 12 * hKc k N)
section dep4
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) {D : ℕ}
  (hin : InputsD P N self k BI MO NO D)
include hP hin in
theorem depFIN (u v : ℕ) (hu : u < N) (hv : v < N) (Y : ℕ) (hDY : D ≤ Y)
    (hst : ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (stIdx k N (roundSchedule k N) i p b)) ≤ Y) :
    ∀ p < 2, ∀ b < Z.Wfun k N,
      dep P N self (padN 16 [2, u, v, hNc N + 1 + Lc k N, 1, 0, 8 + p, b]) ≤
        Y + 1 + 12 * (hNc N + 1 + Lc k N) := by
  obtain ⟨c3, e⟩ := envFIN (N := N) hP u v hu hv
  have key := csDot_dep P N self ((0, roundRoot k BI MO NO) :: c3) 16 3 [2, u, v] hNE (lE k) (wE k)
    (fun i => isLt i .N) (fun i p b => rSTfin k (tE k) i p b)
    (fun i q b => BI i (.v 1) (.v 2) q b) (hNc N) (Lc k N) (Z.Wfun k N)
    (by simp) (by simp) (by simp) e Y
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := ref_dep P N self ((0, roundRoot k BI MO NO) :: c3) 16 0 [] [2, u, v, 0, s, kk, 8 + p, b]
        (roundRoot k BI MO NO) rfl (ctxFind_root0 k BI MO NO c3) [1, 8]
        [tE k, dotI (lE k) (.v (3 + 2)), hKE k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (3 + 2))]
        [1, roundSchedule k N, 8, kk / (2 * 2 ^ Lc k N), hKc k N, 1, 0, 8 + p, kk % 2 ^ Lc k N]
        (by
          simp only [roundRoot, rndBlk, walk, walkL, stLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hKE, eval_tE, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrST (N := N) hP (roundSchedule k N) (kk / (2 * 2 ^ Lc k N)) p
            (kk % 2 ^ Lc k N) (by omega) (by omega) hp (by omega)
          simpa using this)
        (by simp [lexS])
      have hb' := hst (kk / (2 * 2 ^ Lc k N)) p (kk % 2 ^ Lc k N) (by omega) hp (by omega)
      simp only [lv0, rSTfin, List.cons_append, List.nil_append] at this ⊢
      exact and_le_of this (by simpa [stIdx] using hb'))
    (by
      intro s kk p b hs hkk hp hb hmk hkb
      have hmk' : kk / (2 * 2 ^ Lc k N) < N := by
        by_contra hcon
        simp [lv0, hcon] at hmk
      have := hdBI hin ((0, roundRoot k BI MO NO) :: c3) 16 (lv0 16 [2, u, v] s kk p b)
        (dotI (lE k) (.v (3 + 2))) (.v 1) (.v 2) (dotQ (lE k) (.v (3 + 2)))
        (.sub (.v (3 + 4)) (dotJ (lE k) (.v (3 + 2))))
      simp only [lv0, ev_sub, eval_dotI, eval_dotQ, eval_dotJ, eval_lE, List.cons_append,
        List.nil_append, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      have h := this hmk' hu hv (Nat.mod_lt _ (by norm_num)) (by omega)
      exact ⟨h.1, le_trans h.2 hDY⟩)
  intro p hp b hb
  have := key p hp b hb
  simpa [csSumOut] using this
include hP hin in
theorem depRound (r : ℕ) (hr : r < roundSchedule k N + 1) (X : ℕ) (hX : D + 1 + 2 * hNc N ≤ X)
    (hst : 0 < r → ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (stIdx k N (r - 1) i p b)) ≤ X) :
    ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (stIdx k N r i p b)) ≤ X + dDelta k N := by
  have hfb : ∀ i tm p b, i < N + 1 → tm < 4 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 [1, r, 0, i, tm, p, b]) ≤ X + 1 := fun i tm p b hi htm hp hb =>
    depFB hP r i tm p b hr hi htm hp hb X hst
  set Y2 := X + 1 + 1 + 12 * (2 + 1 + Lc k N) with hY2
  have hcand : ∀ c i p b, c < numK k N → i < N + 1 → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (candIdx k N r c i p b)) ≤ Y2 := fun c i p b hc hi hp hb =>
    depCAND hP hin r c i hr hc hi (X + 1) (by omega) hfb p hp b hb
  set Y3 := Y2 + 1 + 12 * (hNc N + 1 + Lc k N) with hY3
  have hzm : ∀ c u v p b, c < numK k N → u < N → v < N → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (zmIdx k N r c u v p b)) ≤ Y3 := fun c u v p b hc hu hv hp hb =>
    depZM hP hin r c u v hr hc hu hv Y2 (by omega)
      (fun i p b hi hp hb => hcand c i p b hc hi hp hb) p hp b hb
  set Y4 := Y3 + 1 + 12 * (hNc N + 1 + Lc k N) with hY4
  have hgr : ∀ c u w p b, c < numK k N → u < N → w < N → p < 2 → b < Z.Wfun k N →
      dep P N self (padN 16 (grIdx k N r c u w p b)) ≤ Y4 := fun c u w p b hc hu hw hp hb =>
    depGR hP r c u w hr hc hu hw Y3
      (fun u v p b hu hv hp hb => hzm c u v p b hc hu hv hp hb) p hp b hb
  set Y5 := Y4 + 64 * (hNc N + 1) * (hNc N + Lc k N + 1) with hY5
  have hnz2 : ∀ c d sl, c < numK k N → d < N + 1 → sl < 2 →
      dep P N self (padN 16 [1, r, 5, c, d, sl]) ≤ Y5 + 1 := fun c d sl hc hd hsl =>
    depNZ2 hP r c d sl hr hc hd hsl Y5
      (depNZ hP r c hr hc Y4 (fun u w p b hu hw hp hb => hgr c u w p b hc hu hw hp hb) d (by omega))
  have hcmp : ∀ a b kd, a < numK k N → b < numK k N → kd < 2 →
      dep P N self (padN 16 [1, r, 6, a, b, kd, hNc N, 0]) ≤ Y5 + 1 + 1 + hNc N :=
    fun a b kd ha hb hkd => depCMP hP r a b kd hr ha hb hkd (Y5 + 1) hnz2
  have hsel : ∀ c, c < numK k N →
      dep P N self (padN 16 [1, r, 7, c, hKc k N, 0]) ≤ Y5 + 1 + 1 + hNc N + 1 + hKc k N :=
    fun c hc => depSEL hP hin r c hr hc _ (by omega) hcmp
  intro i p b hi hp hb
  have := depST hP r i hr hi (Y5 + 1 + 1 + hNc N + 1 + hKc k N) hsel
    (fun c i p b hc hi hp hb => le_trans (hcand c i p b hc hi hp hb) (by omega)) p hp b hb
  refine le_trans this (le_of_eq ?_)
  simp only [hY5, hY4, hY3, hY2, dDelta]
  ring
include hP hin in
theorem depST_all : ∀ r ≤ roundSchedule k N, ∀ i p b, i < N + 1 → p < 2 → b < Z.Wfun k N →
    dep P N self (padN 16 (stIdx k N r i p b)) ≤ (D + 1 + 2 * hNc N) + (r + 1) * dDelta k N := by
  intro r
  induction r with
  | zero =>
    intro hr i p b hi hp hb
    have := depRound hP hin 0 (by omega) (D + 1 + 2 * hNc N) le_rfl
      (fun h => absurd h (lt_irrefl 0)) i p b hi hp hb
    simpa using this
  | succ r ih =>
    intro hr i p b hi hp hb
    have := depRound hP hin (r + 1) (by omega) ((D + 1 + 2 * hNc N) + (r + 1) * dDelta k N)
      (by omega) (fun _ => by simpa using ih (by omega)) i p b hi hp hb
    refine le_trans this (le_of_eq ?_)
    ring
end dep4
theorem rb_two_pow_logBound (N : ℕ) : N + 2 ≤ 2 ^ logBound N := by
  unfold logBound
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
theorem rb_clog_le_of (N a b x : ℕ) (hx : x ≤ 2 ^ a * (N + 2) ^ b) :
    Nat.clog 2 x ≤ a + b * logBound N := by
  apply Nat.clog_le_of_le_pow
  calc x ≤ 2 ^ a * (N + 2) ^ b := hx
    _ ≤ 2 ^ a * (2 ^ logBound N) ^ b :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rb_two_pow_logBound N) _)
    _ = 2 ^ (a + b * logBound N) := by rw [← pow_mul, ← pow_add, Nat.mul_comm (logBound N)]
theorem rb_fieldCard_le (m : ℕ) : fieldCard m ≤ 2 * max 2 m := by
  have hm : 2 ≤ max 2 m := le_max_left _ _
  have e : fieldCard m = 2 ^ Nat.clog 2 (max 2 m) := rfl
  rw [e]
  have h1 : 1 ≤ Nat.clog 2 (max 2 m) := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hm)
  have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < max 2 m by omega)
  have h3 : 2 ^ Nat.clog 2 (max 2 m) = 2 * 2 ^ (Nat.clog 2 (max 2 m)).pred := by
    rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h1).symm
  omega
theorem rb_fieldCard_sq (N m : ℕ) (hm : m ≤ N + 1) : fieldCard m ≤ (N + 2) ^ 2 := by
  have := rb_fieldCard_le m
  have h : 2 * max 2 m ≤ (N + 2) ^ 2 := by
    have : max 2 m ≤ N + 2 := max_le (by omega) (by omega)
    nlinarith
  omega
theorem rb_numK_le (k N : ℕ) (hk : 0 < k) : numK k N ≤ (N + 2) ^ (9 * k + 1) := by
  unfold numK seedCard
  apply max_le
  · calc fieldCard N ^ 4 ≤ ((N + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (rb_fieldCard_sq N N (by omega)) 4
      _ = (N + 2) ^ 8 := by ring
      _ ≤ (N + 2) ^ (9 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · calc (fieldCard (N + 1) ^ 4) ^ k * 2 ^ k * (N + 1)
        ≤ (((N + 2) ^ 2) ^ 4) ^ k * (N + 2) ^ k * (N + 2) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (by omega)
          · exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (rb_fieldCard_sq N (N + 1) le_rfl) 4) k
          · exact Nat.pow_le_pow_left (by omega) k
      _ = (N + 2) ^ (9 * k + 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]; congr 1; ring
theorem rb_hN (N : ℕ) : hNc N ≤ logBound N := by
  have := rb_clog_le_of N 0 1 (N + 1) (by simp)
  simpa using this
theorem rb_L (k N : ℕ) : Lc k N ≤ (8 * k + 8) + 2 * logBound N :=
  rb_clog_le_of N _ _ _ le_rfl
theorem rb_hK (k N : ℕ) (hk : 0 < k) : hKc k N ≤ (9 * k + 1) * logBound N := by
  have := rb_clog_le_of N 0 (9 * k + 1) (numK k N) (by simpa using rb_numK_le k N hk)
  simpa using this
theorem rb_T (k N : ℕ) : roundSchedule k N + 1 ≤ (2 * 50 ^ k * (k + 1) + 1) * logBound N := by
  have hl : 1 ≤ logBound N := by unfold logBound; omega
  have h2 := rb_two_pow_logBound N
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hlog : Nat.log2 (k * N + 1) < k + logBound N := by
    rw [Nat.log2_lt (by omega), pow_add]
    have : k * N ≤ 2 ^ k * N := Nat.mul_le_mul_right _ hk2.le
    nlinarith
  unfold roundSchedule
  have : Nat.log2 (k * N + 1) + 1 ≤ (k + 1) * logBound N := by nlinarith
  have h50 : 1 ≤ 50 ^ k := Nat.one_le_pow _ _ (by norm_num)
  calc 2 * 50 ^ k * (Nat.log2 (k * N + 1) + 1) + 1 ≤ 2 * 50 ^ k * ((k + 1) * logBound N) + logBound N :=
        Nat.add_le_add (Nat.mul_le_mul_left _ this) hl
    _ = (2 * 50 ^ k * (k + 1) + 1) * logBound N := by ring
theorem rb_final (k N D : ℕ) (hk : 0 < k) :
    (D + 1 + 2 * hNc N) + (roundSchedule k N + 1) * dDelta k N + 1 + 12 * (hNc N + 1 + Lc k N) ≤
      D + (526 * (2 * 50 ^ k * (k + 1) + 1) * (9 * k + 20) ^ 2 + 36 * (9 * k + 20) + 4) *
        logBound N ^ 3 := by
  set l := logBound N with hl0
  have hl : 1 ≤ l := by rw [hl0]; unfold logBound; omega
  set M := 9 * k + 20 with hM
  set x := M * l with hx
  have hM1 : 1 ≤ M := by omega
  have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hN := rb_hN N
  have hL := rb_L k N
  have hK := rb_hK k N hk
  have hT := rb_T k N
  rw [← hl0] at hN hL hK hT
  have hlx : l ≤ x := Nat.le_mul_of_pos_left _ (by omega)
  have hNx : hNc N ≤ x := le_trans hN hlx
  have hLx : Lc k N ≤ x := by
    have : (8 * k + 8) + 2 * l ≤ M * l := by
      have : (8 * k + 8) ≤ (8 * k + 8) * l := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  have hKx : hKc k N ≤ x := le_trans hK (Nat.mul_le_mul_right _ (by omega))
  have hprod : (hNc N + 1) * (hNc N + Lc k N + 1) ≤ (2 * x) * (3 * x) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hxx : x ≤ x * x := Nat.le_mul_self x
  have hΔ : dDelta k N ≤ 526 * (x * x) := by
    unfold dDelta
    nlinarith
  have hTD : (roundSchedule k N + 1) * dDelta k N ≤
      ((2 * 50 ^ k * (k + 1) + 1) * l) * (526 * (x * x)) := Nat.mul_le_mul hT hΔ
  have e1 : ((2 * 50 ^ k * (k + 1) + 1) * l) * (526 * (x * x)) =
      526 * (2 * 50 ^ k * (k + 1) + 1) * M ^ 2 * l ^ 3 := by rw [hx]; ring
  have hl3 : l ≤ l ^ 3 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 3 := Nat.pow_le_pow_right hl (by norm_num)
  have hrest : 1 + 2 * hNc N + 1 + 12 * (hNc N + 1 + Lc k N) ≤ (36 * M + 4) * l ^ 3 := by
    have : 1 + 2 * hNc N + 1 + 12 * (hNc N + 1 + Lc k N) ≤ (36 * M + 4) * l := by
      have : hNc N + 1 + Lc k N ≤ 3 * x := by omega
      have : 2 * hNc N ≤ 2 * l := by omega
      rw [hx] at *
      nlinarith
    exact le_trans this (Nat.mul_le_mul_left _ hl3)
  have := hTD.trans (le_of_eq e1)
  nlinarith
theorem round_dep_proof (k : ℕ) (hk : 0 < k) : ∃ C : ℕ, ∀ (P : Prog) (N self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (_hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) (D : ℕ)
    (_hin : InputsD P N self k BI MO NO D),
    ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      dep P N self (roundOut k N u v p b) ≤ D + C * logBound N ^ 3 := by
  refine ⟨526 * (2 * 50 ^ k * (k + 1) + 1) * (9 * k + 20) ^ 2 + 36 * (9 * k + 20) + 4, ?_⟩
  intro P N self BI MO NO hP D hin u v p b hu hv hp hb
  have hst := depST_all hP hin (roundSchedule k N) le_rfl
  have := depFIN hP hin u v hu hv _ (by omega) hst p hp b hb
  have hf := rb_final k N D hk
  unfold roundOut roundR
  exact le_trans this (by simpa using hf)
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem round_dep (k : ℕ) (hk : 0 < k) : ∃ C : ℕ, ∀ (P : Prog) (N self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) (D : ℕ)
    (hin : InputsD P N self k BI MO NO D),
    ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      dep P N self (roundOut k N u v p b) ≤ D + C * logBound N ^ 3  :=
  @CommutativeRankNC.Approximation.UC.Round.round_dep_proof k hk
end CommutativeRankNC.Approximation.UC.Round
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
theorem round_out_inr_proof (k : ℕ) (P : Prog) (N self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) :
    ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      List.Forall₂ (· < ·) (roundOut k N u v p b) ((declAt P self).dimsN N) := by
  intro u v p b hu hv hp hb
  have := inrFIN (N := N) hP u v p b hu hv hp hb
  unfold roundOut roundR
  simpa using this
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem round_out_inr (k : ℕ) (P : Prog) (N self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self)) :
    ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      List.Forall₂ (· < ·) (roundOut k N u v p b) ((declAt P self).dimsN N)  :=
  @CommutativeRankNC.Approximation.UC.Round.round_out_inr_proof k P N self BI MO NO hP
end CommutativeRankNC.Approximation.UC.Round
end


