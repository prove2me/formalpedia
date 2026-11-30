-- Prove2me | Definitions.hex_86.hex_ee.Def_CommutativeRankNC_Approximation_L3_RoundC
-- name    : CommutativeRankNC_Approximation_L3_RoundC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:54.315307+00:00
-- url     : https://prove2.me/theorems/86eeecc1-b726-56ac-bccd-fa6af498fe19
-- title:
--   Boosting rounds as a circuit block (part 3): round invariant
-- statement:
--   Main value theorem of the round component: for an input of length $N$, after round $j\le T$ the state held by the circuit is congruent modulo $2^W$ to the integer state $\mathrm{st}_j$ of the integer boosting algorithm, and the output entries are congruent to the entries of $\sum_i a_i B^{\mathbb Z}_i$ for the final state.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_25.hex_db.Def_CommutativeRankNC_Approximation_L3_RoundB
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
include hP in
theorem nz2_ref (r a d sl : ℕ) (c3 : List (ℕ × Block)) (rest : List ℕ)
    (hr : r < roundSchedule k x.length + 1) (ha : a < numK k x.length) (hd : d < x.length + 1)
    (hsl : sl < 2) (hlex : lexS [5, a, d, sl] rest) (ea ed esl : E)
    (h1 : ea.eval x.length (padN 16 ([1, r] ++ rest)) = a)
    (h2 : ed.eval x.length (padN 16 ([1, r] ++ rest)) = d)
    (h3 : esl.eval x.length (padN 16 ([1, r] ++ rest)) = sl) :
    ROk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rNZ2 ea ed esl) ∧
    refV P x self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rNZ2 ea ed esl) =
      vl P x self [1, r, 5, a, d, sl] := by
  have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] rest (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [5] [ea, ed, esl] [5, a, d, sl]
    (by simp only [rndBody, walk, walkL, nz2Leaf, List.map, h1, h2, h3, ev_c])
    (by simpa using inrNZ2 (N := x.length) hP r a d sl hr ha hd hsl) hlex
  simpa [rNZ2, vl] using this
include hP in
theorem valCMP (r a b kd : ℕ) (hr : r < roundSchedule k x.length + 1) (ha : a < numK k x.length)
    (hb : b < numK k x.length) (hkd : kd < 2) :
    vl P x self [1, r, 6, a, b, kd, hNc x.length, 0] =
      if kd = 0 then decide (∃ d < x.length + 1, vl P x self (nzIdxR k x.length r a d) = false ∧
          vl P x self (nzIdxR k x.length r b d) = true)
      else decide (∀ d < x.length + 1, vl P x self (nzIdxR k x.length r b d) = false ∨
          vl P x self (nzIdxR k x.length r a d) = true) := by
  obtain ⟨c3, e⟩ := envCMP (N := x.length) hP r a b kd hr ha hb hkd
  have hNh := N_le_hN x.length
  have nz := fun c d (hc : c < numK k x.length) (hd : d < x.length + 1) (sl : ℕ) (hsl : sl < 2) =>
    valNZ2 hP r c d sl hr hc hd hsl
  have key := tree_val x e (hNc x.length) (by simp) (decide (0 < kd))
    (by intro dq; simp)
    (fun d => if kd = 0 then
        (decide (d < x.length + 1) && !vl P x self (nzIdxR k x.length r a d) &&
          vl P x self (nzIdxR k x.length r b d))
      else (!decide (d < x.length + 1) || !vl P x self (nzIdxR k x.length r b d) ||
          vl P x self (nzIdxR k x.length r a d)))
    (by
      intro d _
      by_cases hd : d < x.length + 1
      · have ra := fun sl (hsl : sl < 2) => nz2_ref hP r a d sl c3 [6, a, b, kd, 0, d] hr ha hd hsl
          (by simp [lexS]) (.v 3) (.v (6 + 1)) (.c sl) (by simp) (by simp) rfl
        have rb := fun sl (hsl : sl < 2) => nz2_ref hP r b d sl c3 [6, a, b, kd, 0, d] hr hb hd hsl
          (by simp [lexS]) (.v 4) (.v (6 + 1)) (.c sl) (by simp) (by simp) rfl
        simp only [List.cons_append, List.nil_append] at ra rb
        have hd' : (E.v (6 + 1)).eval x.length (padN 16 [1, r, 6, a, b, kd, 0, d]) <
            (E.add .N (.c 1)).eval x.length (padN 16 [1, r, 6, a, b, kd, 0, d]) := by simp; omega
        by_cases hk0 : kd = 0
        · subst hk0
          simp only [cmpS, List.cons_append, List.nil_append, BOk, bv]
          rw [if_pos hd', if_pos hd']
          simp only [ev_c, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero,
            if_pos (show 0 < 1 by norm_num), BOk, bv]
          refine ⟨⟨(ra 1 (by norm_num)).1, (rb 0 (by norm_num)).1⟩, ?_⟩
          rw [(ra 1 (by norm_num)).2, (rb 0 (by norm_num)).2, nz a d ha hd 1 (by norm_num),
            nz b d hb hd 0 (by norm_num)]
          simp [hd]
        · have hk1 : kd = 1 := by omega
          subst hk1
          simp only [cmpS, List.cons_append, List.nil_append, BOk, bv]
          rw [if_pos hd', if_pos hd']
          simp only [ev_c, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero, Nat.lt_irrefl,
            if_false, BOk, bv]
          refine ⟨⟨(rb 1 (by norm_num)).1, (ra 0 (by norm_num)).1⟩, ?_⟩
          rw [(rb 1 (by norm_num)).2, (ra 0 (by norm_num)).2, nz b d hb hd 1 (by norm_num),
            nz a d ha hd 0 (by norm_num)]
          simp [hd]
      · have hd' : ¬ (E.v (6 + 1)).eval x.length (padN 16 [1, r, 6, a, b, kd, 0, d]) <
            (E.add .N (.c 1)).eval x.length (padN 16 [1, r, 6, a, b, kd, 0, d]) := by simp; omega
        simp only [cmpS, List.cons_append, List.nil_append, BOk, bv]
        rw [if_neg hd', if_neg hd']
        simp only [ev_c, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero]
        by_cases hk0 : kd = 0
        · subst hk0; simp [hd]
        · have hk1 : kd = 1 := by omega
          subst hk1; simp [hd])
  simp only [List.cons_append, List.nil_append] at key
  rw [vl, key]
  by_cases hk0 : kd = 0
  · subst hk0
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, if_true]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨d, _, ⟨h1, h2⟩, h3⟩; exact ⟨d, h1, h2, h3⟩
    · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, by omega, ⟨h1, h2⟩, h3⟩
  · have hk1 : kd = 1 := by omega
    subst hk1
    simp only [Nat.zero_lt_one, decide_true, if_true, one_ne_zero, if_false]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h d hd
      rcases h d (by omega) with (h1 | h1) | h1
      · simp at h1; omega
      · exact Or.inl h1
      · exact Or.inr h1
    · intro h d _
      by_cases hd : d < x.length + 1
      · rcases h d hd with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · exact Or.inl (Or.inl (by simp [hd]))
end vals
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem realB_min (k N n m r c : ℕ) :
    realB k N n m (if r < 1 then 0 else 1) c = realB k N n m r c := by
  by_cases h : r < 1
  · have : r = 0 := by omega
    subst this; rfl
  · rw [if_neg h]; simp [realB, show r ≠ 0 by omega]
def cmpV (P : Prog) (x : List Bool) (self r a b kd : ℕ) : Bool :=
  vl P x self [1, r, 6, a, b, kd, hNc x.length, 0]
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
include hP hin in
theorem rl_ref (hm : m ≤ x.length) (hn : n ≤ x.length) (r c' pol : ℕ) (c3 : List (ℕ × Block))
    (rest : List ℕ) (hc : c' < numK k x.length) (hpol : pol < 2)
    (hlex' : lexS [0, 1, (if r < 1 then 0 else 1), c', pol, 2 * hNc x.length, 0] rest)
    (ec : E) (h1 : ec.eval x.length (padN 16 rest) = c')
    (hr1 : (E.v 1).eval x.length (padN 16 rest) = r) :
    ROk P x.length self (rctx k BI MO NO c3) 16 (padN 16 rest)
      (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) ec (.c pol)) ∧
    refV P x self (rctx k BI MO NO c3) 16 (padN 16 rest)
      (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) ec (.c pol)) =
      decide (realB k x.length n m r c' = true ↔ pol = 0) := by
  unfold rRL
  have := ref_ok P x self (rctx k BI MO NO c3) 16 0 [] rest (roundRoot k BI MO NO) rfl
    (ctxFind_rctx0 k BI MO NO c3) [0, 1]
    [E.lt (.v 1) (.c 1) (.c 0) (.c 1), ec, .c pol, .mul (.c 2) hNE, .c 0]
    [0, 1, (if r < 1 then 0 else 1), c', pol, 2 * hNc x.length, 0]
    (by
      simp only [roundRoot, tabBlk, walk, walkL, rlLeaf, tree, List.map, ev_lt, ev_c, ev_mul,
        eval_hNE, List.nil_append, h1, hr1])
    (by
      simpa using inrRL (N := x.length) hP (if r < 1 then 0 else 1) c' pol (by split_ifs <;> omega)
        hc hpol)
    hlex'
  simp only [List.nil_append] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, valRL hP hin hm hn _ c' pol (by split_ifs <;> omega) hc hpol, realB_min]
include hP in
theorem cmp_ref (r a b kd : ℕ) (c3 : List (ℕ × Block)) (rest : List ℕ)
    (hr : r < roundSchedule k x.length + 1) (ha : a < numK k x.length) (hb : b < numK k x.length)
    (hkd : kd < 2) (hlex : lexS [6, a, b, kd, hNc x.length, 0] rest) (ea eb ekd : E)
    (h1 : ea.eval x.length (padN 16 ([1, r] ++ rest)) = a)
    (h2 : eb.eval x.length (padN 16 ([1, r] ++ rest)) = b)
    (h3 : ekd.eval x.length (padN 16 ([1, r] ++ rest)) = kd) :
    ROk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rCMP ea eb ekd) ∧
    refV P x self (rctx k BI MO NO c3) 16 (padN 16 ([1, r] ++ rest)) (rCMP ea eb ekd) =
      cmpV P x self r a b kd := by
  have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] rest (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [6] [ea, eb, ekd, hNE, .c 0] [6, a, b, kd, hNc x.length, 0]
    (by simp only [rndBody, walk, walkL, cmpLeaf, tree, List.map, h1, h2, h3, ev_c, eval_hNE])
    (by simpa using inrCMP (N := x.length) hP r a b kd hr ha hb hkd) hlex
  simpa [rCMP, cmpV, vl] using this
include hP hin in
theorem valSEL (hm : m ≤ x.length) (hn : n ≤ x.length) (r c : ℕ)
    (hr : r < roundSchedule k x.length + 1) (hc : c < numK k x.length) :
    vl P x self [1, r, 7, c, hKc k x.length, 0] =
      decide (realB k x.length n m r c = true ∧
        (∀ c' < c, realB k x.length n m r c' = true → cmpV P x self r c' c 0 = true) ∧
        (∀ c' < numK k x.length, c < c' → realB k x.length n m r c' = true →
          cmpV P x self r c c' 1 = true)) := by
  obtain ⟨c3, e⟩ := envSEL (N := x.length) hP r c hr hc
  have hKh := K_le_hK k x.length
  have key := tree_val x e (hKc k x.length) (by simp) true (by intro dq; simp)
    (fun c' => if c' < c then (!realB k x.length n m r c' || cmpV P x self r c' c 0)
      else if c' = c then realB k x.length n m r c
      else if c' < numK k x.length then (!realB k x.length n m r c' || cmpV P x self r c c' 1)
      else true)
    (by
      intro c' _
      have e1 : (E.v (4 + 1)).eval x.length (padN 16 ([1, r, 7, c] ++ [0, c'])) = c' := by simp
      have e3 : (E.v 3).eval x.length (padN 16 ([1, r, 7, c] ++ [0, c'])) = c := by simp
      have e4 : (E.add (.v 3) (.c 1)).eval x.length (padN 16 ([1, r, 7, c] ++ [0, c'])) = c + 1 := by
        simp
      have e5 : (kE k).eval x.length (padN 16 ([1, r, 7, c] ++ [0, c'])) = numK k x.length := by simp
      have hr1 : (E.v 1).eval x.length (padN 16 ([1, r, 7, c] ++ [0, c'])) = r := by simp
      simp only [selSg, BOk, bv, e1, e3, e4, e5]
      by_cases h1 : c' < c
      · rw [if_pos h1, if_pos h1, if_pos h1]
        have ra := rl_ref hP hin hm hn r c' 1 c3 ([1, r, 7, c] ++ [0, c']) (by omega) (by norm_num)
          (by simp [lexS]) (.v (4 + 1)) e1 hr1
        have rc := cmp_ref hP r c' c 0 c3 [7, c, 0, c'] hr (by omega) hc (by norm_num)
          (by simp [lexS]) (.v (4 + 1)) (.v 3) (.c 0) (by simpa using e1) (by simpa using e3) rfl
        simp only [List.cons_append, List.nil_append] at ra rc ⊢
        refine ⟨⟨ra.1, rc.1⟩, ?_⟩
        rw [ra.2, rc.2]
        cases realB k x.length n m r c' <;> simp
      · rw [if_neg h1, if_neg h1, if_neg h1]
        by_cases h2 : c' < c + 1
        · have h3 : c' = c := by omega
          rw [if_pos h2, if_pos h2, if_pos h3]
          have ra := rl_ref hP hin hm hn r c 0 c3 ([1, r, 7, c] ++ [0, c']) hc (by norm_num)
            (by simp [lexS]) (.v 3) e3 hr1
          simp only [cpy, BOk, bv, List.cons_append, List.nil_append] at ra ⊢
          refine ⟨⟨ra.1, ra.1⟩, ?_⟩
          rw [ra.2, Bool.or_self]
          cases realB k x.length n m r c <;> simp
        · rw [if_neg h2, if_neg h2, if_neg (by omega : ¬ c' = c)]
          by_cases h4 : c' < numK k x.length
          · rw [if_pos h4, if_pos h4, if_pos h4]
            have ra := rl_ref hP hin hm hn r c' 1 c3 ([1, r, 7, c] ++ [0, c']) h4 (by norm_num)
              (by simp [lexS]) (.v (4 + 1)) e1 hr1
            have rc := cmp_ref hP r c c' 1 c3 [7, c, 0, c'] hr hc h4 (by norm_num)
              (by simp [lexS]) (.v 3) (.v (4 + 1)) (.c 1) (by simpa using e3) (by simpa using e1) rfl
            simp only [List.cons_append, List.nil_append] at ra rc ⊢
            refine ⟨⟨ra.1, rc.1⟩, ?_⟩
            rw [ra.2, rc.2]
            cases realB k x.length n m r c' <;> simp
          · rw [if_neg h4, if_neg h4, if_neg h4]
            simp)
  simp only [List.cons_append, List.nil_append] at key
  rw [vl, key]
  simp only [if_true]
  rw [decide_eq_decide]
  constructor
  · intro h
    have hc' := h c (by omega)
    simp only [Nat.lt_irrefl, if_false, if_true] at hc'
    refine ⟨hc', ?_, ?_⟩
    · intro c' h1 hr'
      have := h c' (by omega)
      simp only [h1, if_true, hr', Bool.not_true, Bool.false_or] at this
      exact this
    · intro c' h2 h1 hr'
      have := h c' (by omega)
      simp only [show ¬ c' < c by omega, show c' ≠ c by omega, h2, if_false, if_true, hr',
        Bool.not_true, Bool.false_or] at this
      exact this
  · rintro ⟨h0, h1, h2⟩ c' _
    by_cases ha : c' < c
    · simp only [ha, if_true]
      cases hrc : realB k x.length n m r c'
      · simp
      · simp [h1 c' ha hrc]
    · by_cases hb : c' = c
      · subst hb; simp [h0]
      · by_cases hk : c' < numK k x.length
        · simp only [ha, hb, hk, if_false, if_true]
          cases hrc : realB k x.length n m r c'
          · simp
          · simp [h2 c' hk (by omega) hrc]
        · simp [ha, hb, hk]
end vals
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem zrank_le {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) : Z.zrank B a ≤ n := by
  unfold Z.zrank; exact Matrix.rank_le_width _
def GRok (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (P : Prog) (x : List Bool) (self r : ℕ) : Prop :=
  ∀ c < numK k x.length, ∀ u w, u < x.length → w < x.length →
    (csv (fun p b => vl P x self (grIdx k x.length r c u w p b)) (Z.Wfun k x.length) : ℤ) ≡
      grZ k B x.length r c u w [ZMOD 2 ^ Z.Wfun k x.length]
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n) (hk : 0 < k) (hx : x.length = (encodeInput B).length)
include hP hk hx in
theorem nzv_eq (r c : ℕ) (hr : r < roundSchedule k x.length + 1) (hc : c < numK k x.length)
    (hgr : GRok k B P x self r) (hre : realB k x.length n m r c = true) (d : ℕ) (hd : d ≤ x.length) :
    vl P x self (nzIdxR k x.length r c d) = decide (d ≤ Z.zrank B (coefv k B x.length r c)) := by
  have h1 := Z.bsz_le B
  rw [valNZ hP B r c hr hc (hgr c hc) d hd]
  rw [decide_eq_decide]
  exact nz_iff k B x.length hk (by omega) (by omega) hx r (by omega) c hc hre d
include hP hk hx in
theorem cmp0_eq (r a b : ℕ) (hr : r < roundSchedule k x.length + 1) (ha : a < numK k x.length)
    (hb : b < numK k x.length) (hgr : GRok k B P x self r) (hra : realB k x.length n m r a = true)
    (hrb : realB k x.length n m r b = true) :
    cmpV P x self r a b 0 = decide (Z.zrank B (coefv k B x.length r a) <
      Z.zrank B (coefv k B x.length r b)) := by
  have h1 := Z.bsz_le B
  have hzb := zrank_le B (coefv k B x.length r b)
  rw [cmpV, valCMP hP r a b 0 hr ha hb (by norm_num), if_pos rfl, decide_eq_decide]
  constructor
  · rintro ⟨d, hd, h2, h3⟩
    rw [nzv_eq hP B hk hx r a hr ha hgr hra d (by omega)] at h2
    rw [nzv_eq hP B hk hx r b hr hb hgr hrb d (by omega)] at h3
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h2 h3
    omega
  · intro h
    refine ⟨Z.zrank B (coefv k B x.length r b), by omega, ?_, ?_⟩
    · rw [nzv_eq hP B hk hx r a hr ha hgr hra _ (by omega)]; simp; omega
    · rw [nzv_eq hP B hk hx r b hr hb hgr hrb _ (by omega)]; simp
include hP hk hx in
theorem cmp1_eq (r a b : ℕ) (hr : r < roundSchedule k x.length + 1) (ha : a < numK k x.length)
    (hb : b < numK k x.length) (hgr : GRok k B P x self r) (hra : realB k x.length n m r a = true)
    (hrb : realB k x.length n m r b = true) :
    cmpV P x self r a b 1 = decide (Z.zrank B (coefv k B x.length r b) ≤
      Z.zrank B (coefv k B x.length r a)) := by
  have h1 := Z.bsz_le B
  have hzb := zrank_le B (coefv k B x.length r b)
  rw [cmpV, valCMP hP r a b 1 hr ha hb (by norm_num), if_neg (by norm_num), decide_eq_decide]
  constructor
  · intro h
    have := h (Z.zrank B (coefv k B x.length r b)) (by omega)
    rw [nzv_eq hP B hk hx r a hr ha hgr hra _ (by omega),
      nzv_eq hP B hk hx r b hr hb hgr hrb _ (by omega)] at this
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at this
    omega
  · intro h d hd
    rw [nzv_eq hP B hk hx r a hr ha hgr hra _ (by omega),
      nzv_eq hP B hk hx r b hr hb hgr hrb _ (by omega)]
    simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    omega
include hP hk hx in
theorem valSEL' {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (r c : ℕ) (hr : r < roundSchedule k x.length + 1) (hc : c < numK k x.length)
    (hgr : GRok k B P x self r) :
    vl P x self [1, r, 7, c, hKc k x.length, 0] = true ↔ selCond k B x.length n m r c := by
  have h1 := Z.bsz_le B
  rw [valSEL hP hin (by omega) (by omega) r c hr hc, decide_eq_true_eq]
  unfold selCond
  constructor
  · rintro ⟨h0, h2, h3⟩
    refine ⟨h0, fun c' hc' hrc => ?_, fun c' hc' hcK hrc => ?_⟩
    · have := h2 c' hc' hrc
      rwa [cmp0_eq hP B hk hx r c' c hr (by omega) hc hgr hrc h0, decide_eq_true_eq] at this
    · have := h3 c' hcK hc' hrc
      rwa [cmp1_eq hP B hk hx r c c' hr hc hcK hgr h0 hrc, decide_eq_true_eq] at this
  · rintro ⟨h0, h2, h3⟩
    refine ⟨h0, fun c' hc' hrc => ?_, fun c' hcK hc' hrc => ?_⟩
    · rw [cmp0_eq hP B hk hx r c' c hr (by omega) hc hgr hrc h0, decide_eq_true_eq]
      exact h2 c' hc' hrc
    · rw [cmp1_eq hP B hk hx r c c' hr hc hcK hgr h0 hrc, decide_eq_true_eq]
      exact h3 c' hc' hcK hrc
end vals
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem eval_kE' (k N : ℕ) (σ : List ℕ) : (kE k).eval N σ = numK k N := by simp
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n) (hk : 0 < k) (hx : x.length = (encodeInput B).length)
include hP hk hx in
theorem csvST {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (r i : ℕ) (hr : r < roundSchedule k x.length + 1) (hi : i < x.length + 1)
    (hgr : GRok k B P x self r) (hcand : ∀ c < numK k x.length, CANDok k B P x self r c) :
    (csv (fun p b => vl P x self (stIdx k x.length r i p b)) (Z.Wfun k x.length) : ℤ) ≡
      stv k B x.length r i [ZMOD 2 ^ Z.Wfun k x.length] := by
  obtain ⟨c3, e⟩ := envST (N := x.length) hP r i hr hi
  have hKh := K_le_hK k x.length
  have h1 := Z.bsz_le B
  have key := csSel_val P x self (rctx k BI MO NO c3) 16 4 [1, r, 8, i] (hKE k) (wE k)
    (fun c => isLt c (kE k)) (fun c => rSEL k c) (fun c p b => rCAND k c (.v 3) p b)
    (hKc k x.length) (Z.Wfun k x.length) (by simp) (by simp) e
    (fun c => vl P x self [1, r, 7, c, hKc k x.length, 0])
    (fun c p b => vl P x self [1, r, 1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, b])
    (fun c => decide (c < numK k x.length))
    (by intro s c p b _ _ _ _; simp [lv0]; split_ifs <;> simp_all)
    (by
      intro s c p b hs hc hp hb hm
      simp only [decide_eq_true_eq] at hm
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [8, i, 0, s, c, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [7] [.v (4 + 2), hKE k, .c 0]
        [7, c, hKc k x.length, 0]
        (by
          simp only [rndBody, walk, walkL, selLeaf, tree, List.map, ev_c, eval_hKE,
            List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by simpa using inrSEL (N := x.length) hP r c hr hm)
        (by simp [lexS])
      simpa [lv0, rSEL, vl] using this)
    (by
      intro s c p b hs hc hp hb hm
      simp only [decide_eq_true_eq] at hm
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [8, i, 0, s, c, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [1]
        [.v (4 + 2), .v 3, hCand k, .c 1, .c 0, .add (.c 8) (.c p), .v (4 + 4)]
        [1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, b]
        (by
          simp only [rndBody, walk, walkL, candLeaf, csSum, List.map, ev_c, ev_add, eval_hCand,
            List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by simpa using inrCAND (N := x.length) hP r c i p b hr hm hi hp hb)
        (by simp [lexS])
      simpa [lv0, rCAND, vl] using this)
  have e1 : (fun p b => val P x self (padN 16 ([1, r, 8, i] ++ csSumOut (hKc k x.length) p b)))
      = (fun p b => vl P x self (stIdx k x.length r i p b)) := by
    funext p b; simp [vl, csSumOut, stIdx]
  rw [e1] at key
  refine key.trans ?_
  obtain ⟨cs, hcs, hrcs, hiff, hst⟩ := round_sel k B x.length (by omega) (by omega) r
  rw [Finset.sum_eq_single_of_mem cs (Finset.mem_range.2 (lt_of_lt_of_le hcs hKh))]
  · have hsel : vl P x self [1, r, 7, cs, hKc k x.length, 0] = true :=
      (valSEL' hP B hk hx hin r cs hr hcs hgr).2 ((hiff cs hcs).2 rfl)
    simp only [hcs, decide_true, hsel, Bool.and_self, if_true]
    rw [← hst i (by omega)]
    exact hcand cs hcs i hi
  · intro c _ hne
    by_cases hc : c < numK k x.length
    · have : vl P x self [1, r, 7, c, hKc k x.length, 0] = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hne ((hiff c hc).1 ((valSEL' hP B hk hx hin r c hr hc hgr).1 h))
      simp [this]
    · simp [hc]
end vals
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n) (hk : 0 < k) (hx : x.length = (encodeInput B).length)
include hP hk hx in
theorem stok_all {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (hbib : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡ bintZ B i u v [ZMOD 2 ^ Z.Wfun k x.length]) :
    ∀ r ≤ roundSchedule k x.length, STok k B P x self r := by
  have h1 := Z.bsz_le B
  intro r
  induction r with
  | zero =>
    intro hr
    have hst : 0 < 0 → STok k B P x self (0 - 1) := fun h => absurd h (lt_irrefl 0)
    have hcand : ∀ c < numK k x.length, CANDok k B P x self 0 c := fun c hc i hi =>
      csvCAND hP B hin (by omega) 0 c i (by omega) hc hi hst
    have hgr : GRok k B P x self 0 := fun c hc u w hu hw =>
      csvGR hP B 0 c u w (by omega) hc hu hw (fun u v hu hv =>
        csvZM hP B hin hbib 0 c u v (by omega) hc hu hv (hcand c hc))
    exact fun i hi => csvST hP B hk hx hin 0 i (by omega) hi hgr hcand
  | succ r ih =>
    intro hr
    have hst : 0 < r + 1 → STok k B P x self (r + 1 - 1) := fun _ => ih (by omega)
    have hcand : ∀ c < numK k x.length, CANDok k B P x self (r + 1) c := fun c hc i hi =>
      csvCAND hP B hin (by omega) (r + 1) c i (by omega) hc hi hst
    have hgr : GRok k B P x self (r + 1) := fun c hc u w hu hw =>
      csvGR hP B (r + 1) c u w (by omega) hc hu hw (fun u v hu hv =>
        csvZM hP B hin hbib (r + 1) c u v (by omega) hc hu hv (hcand c hc))
    exact fun i hi => csvST hP B hk hx hin (r + 1) i (by omega) hi hgr hcand
include hP in
theorem csvFIN {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (hbib : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡ bintZ B i u v [ZMOD 2 ^ Z.Wfun k x.length])
    (u v : ℕ) (hu : u < x.length) (hv : v < x.length)
    (hst : STok k B P x self (roundSchedule k x.length)) :
    (csv (fun p b => vl P x self [2, u, v, hNc x.length + 1 + Lc k x.length, 1, 0, 8 + p, b])
      (Z.Wfun k x.length) : ℤ) ≡
      ∑ i ∈ Finset.range x.length, stv k B x.length (roundSchedule k x.length) i * bintZ B i u v
      [ZMOD 2 ^ Z.Wfun k x.length] := by
  obtain ⟨c3, e⟩ := envFIN (N := x.length) hP u v hu hv
  have hWL := W_le_L k x.length
  have hNh := N_le_hN x.length
  have key := csDot_val P x self ((0, roundRoot k BI MO NO) :: c3) 16 3 [2, u, v] hNE (lE k) (wE k)
    (fun i => isLt i .N) (fun i p b => rSTfin k (tE k) i p b)
    (fun i q b => BI i (.v 1) (.v 2) q b) (hNc x.length) (Lc k x.length) (Z.Wfun k x.length)
    (by simp) (by simp) (by simp) hWL e
    (fun i p j => vl P x self (stIdx k x.length (roundSchedule k x.length) i p j))
    (fun i q j => bib i u v q j) (fun i => decide (i < x.length))
    (by intro s kk p b _ _ _ _; simp only [lv0, Lc, eval_isLt, eval_dotI, eval_lE, ev_N, decide_eq_true_eq]; split_ifs <;> simp_all)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := ref_ok P x self ((0, roundRoot k BI MO NO) :: c3) 16 0 [] [2, u, v, 0, s, kk, 8 + p, b]
        (roundRoot k BI MO NO) rfl (ctxFind_root0 k BI MO NO c3) [1, 8]
        [tE k, dotI (lE k) (.v (3 + 2)), hKE k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (3 + 2))]
        [1, roundSchedule k x.length, 8, kk / (2 * 2 ^ Lc k x.length), hKc k x.length, 1, 0, 8 + p,
          kk % 2 ^ Lc k x.length]
        (by
          simp only [roundRoot, rndBlk, walk, walkL, stLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hKE, eval_tE, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrST (N := x.length) hP (roundSchedule k x.length) (kk / (2 * 2 ^ Lc k x.length)) p
            (kk % 2 ^ Lc k x.length) (by omega) (by omega) hp (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rSTfin, vl, stIdx] using this)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := hinBI hin ((0, roundRoot k BI MO NO) :: c3) 16 (lv0 16 [2, u, v] s kk p b)
        (dotI (lE k) (.v (3 + 2))) (.v 1) (.v 2) (dotQ (lE k) (.v (3 + 2)))
        (.sub (.v (3 + 4)) (dotJ (lE k) (.v (3 + 2))))
      simp only [lv0, ev_sub, eval_dotI, eval_dotQ, eval_dotJ, eval_lE, List.cons_append,
        List.nil_append, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      exact this hmk hu hv (Nat.mod_lt _ (by norm_num)) (by omega))
  have e1 : (fun p b => val P x self (padN 16 ([2, u, v] ++
      csSumOut (hNc x.length + 1 + Lc k x.length) p b))) =
      (fun p b => vl P x self [2, u, v, hNc x.length + 1 + Lc k x.length, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut]
  rw [e1] at key
  refine key.trans ?_
  rw [sum_range_mask _ _ (by omega)]
  apply Int.ModEq.sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact Int.ModEq.mul (hst i (by omega)) (hbib i u v hi hu hv)
theorem fin_sum_eq (hm : m ≤ x.length) (T u v : ℕ) (hu : u < n) (hv : v < n) :
    ∑ i ∈ Finset.range x.length, stv k B x.length T i * bintZ B i u v =
      Z.zmat B (Z.stAt k B T).1 ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [sum_range_fin m x.length hm]
  · simp only [Z.zmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, stv, bintZ]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.isLt, dif_pos ⟨i.isLt, hu, hv⟩]
  · intro i hi _
    simp only [bintZ]
    rw [dif_neg (by omega), mul_zero]
end vals
theorem round_val_proof (k : ℕ) (hk : 0 < k) (P : Prog) (x : List Bool) (self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
    {n m : ℕ} (B : Fin m → QMatrix n) (hN : x.length = (encodeInput B).length)
    (bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (hin : InputsV P x self k BI MO NO n m bib)
    (hbib : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡
        (if h : i < m ∧ u < n ∧ v < n then Z.Bint B ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ else 0)
        [ZMOD 2 ^ Z.Wfun k x.length]) :
    ∀ u v (hu : u < n) (hv : v < n),
      (csv (fun p b => val P x self (roundOut k x.length u v p b)) (Z.Wfun k x.length) : ℤ) ≡
        Z.zmat B (Z.stAt k B (roundSchedule k x.length)).1 ⟨u, hu⟩ ⟨v, hv⟩
        [ZMOD 2 ^ Z.Wfun k x.length] := by
  intro u v hu hv
  have h1 := Z.bsz_le B
  have hbib' : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡ bintZ B i u v [ZMOD 2 ^ Z.Wfun k x.length] :=
    fun i u v a b c => by unfold bintZ; exact hbib i u v a b c
  have hst := stok_all hP B hk hN hin hbib' (roundSchedule k x.length) le_rfl
  have key := csvFIN hP B hin hbib' u v (by omega) (by omega) hst
  rw [fin_sum_eq B (by omega) _ u v hu hv] at key
  have e1 : (fun p b => val P x self (roundOut k x.length u v p b)) =
      (fun p b => vl P x self [2, u, v, hNc x.length + 1 + Lc k x.length, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, roundOut, roundR]
  rw [e1]
  exact key
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem round_val (k : ℕ) (hk : 0 < k) (P : Prog) (x : List Bool) (self : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
    {n m : ℕ} (B : Fin m → QMatrix n) (hN : x.length = (encodeInput B).length)
    (bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (hin : InputsV P x self k BI MO NO n m bib)
    (hbib : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡
        (if h : i < m ∧ u < n ∧ v < n then Z.Bint B ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ else 0)
        [ZMOD 2 ^ Z.Wfun k x.length]) :
    ∀ u v (hu : u < n) (hv : v < n),
      (csv (fun p b => val P x self (roundOut k x.length u v p b)) (Z.Wfun k x.length) : ℤ) ≡
        Z.zmat B (Z.stAt k B (roundSchedule k x.length)).1 ⟨u, hu⟩ ⟨v, hv⟩
        [ZMOD 2 ^ Z.Wfun k x.length]  :=
  @CommutativeRankNC.Approximation.UC.Round.round_val_proof k hk P x self BI MO NO hP n m B hN bib hin hbib
end CommutativeRankNC.Approximation.UC.Round
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem roundOutE_eval_proof (k N : ℕ) (σ : List ℕ) (u v p b : E) :
    (roundOutE k u v p b).map (E.eval N σ) =
      roundOut k N (u.eval N σ) (v.eval N σ) (p.eval N σ) (b.eval N σ) := by
  simp only [roundOutE, roundOut, padE, padN, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, ev_c, ev_add, eval_hZ, hNc, Lc]
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem roundOutE_eval (k N : ℕ) (σ : List ℕ) (u v p b : E) :
    (roundOutE k u v p b).map (E.eval N σ) =
      roundOut k N (u.eval N σ) (v.eval N σ) (p.eval N σ) (b.eval N σ)  :=
  @CommutativeRankNC.Approximation.UC.Round.roundOutE_eval_proof k N σ u v p b
end CommutativeRankNC.Approximation.UC.Round
end


