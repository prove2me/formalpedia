-- Prove2me | Definitions.hex_25.hex_db.Def_CommutativeRankNC_Approximation_L3_RoundB
-- name    : CommutativeRankNC_Approximation_L3_RoundB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:52.069448+00:00
-- url     : https://prove2.me/theorems/25db2465-ce70-501a-973f-5bc198556f4d
-- title:
--   Boosting rounds as a circuit block (part 2)
-- statement:
--   Intermediate correctness lemmas of the round component: values of candidate coefficients, candidate matrices, Gram matrices and rank flags in every round.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_83.hex_93.Def_CommutativeRankNC_Approximation_L3_RoundA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
abbrev Lc (k N : ℕ) : ℕ := Nat.clog 2 (Z.Wfun k N)
abbrev hNc (N : ℕ) : ℕ := Nat.clog 2 (N + 1)
abbrev hKc (k N : ℕ) : ℕ := Nat.clog 2 (numK k N)
theorem W_le_L (k N : ℕ) : Z.Wfun k N ≤ 2 ^ Lc k N := Nat.le_pow_clog (by norm_num) _
theorem N_le_hN (N : ℕ) : N + 1 ≤ 2 ^ hNc N := Nat.le_pow_clog (by norm_num) _
theorem K_le_hK (k N : ℕ) : numK k N ≤ 2 ^ hKc k N := Nat.le_pow_clog (by norm_num) _
@[simp] theorem eval_hCand (k N : ℕ) (σ : List ℕ) : (hCand k).eval N σ = 2 + 1 + Lc k N := by
  simp [hCand, dotH, E.eval, Lc]; omega
@[simp] theorem eval_hZ (k N : ℕ) (σ : List ℕ) : (hZ k).eval N σ = hNc N + 1 + Lc k N := by
  simp [hZ, dotH, E.eval, Lc, hNc]; omega
section inr
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
abbrev DN (P : Prog) (self N : ℕ) : List ℕ := (declAt P self).dimsN N
include hP in
theorem inrFA (jj c i tm p b : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hi : i < N + 1) (htm : tm < 4)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [0, 0, jj, c, i, tm, p, b, hNc N, 0]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envFA hP jj c i tm p b hjj hc hi htm hp hb
  have := tree_inr e (hNc N) (by simp) (hNc N) 0 le_rfl (by positivity)
  simpa using this
include hP in
theorem inrRL (jj c pol : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hpol : pol < 2) :
    List.Forall₂ (· < ·) (padN 16 [0, 1, jj, c, pol, 2 * hNc N, 0]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envRL hP jj c pol hjj hc hpol
  have := tree_inr e (2 * hNc N) (by simp [E.eval]) (2 * hNc N) 0 le_rfl (by positivity)
  simpa using this
include hP in
theorem inrFB (r i tm p b : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1) (htm : tm < 4)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 0, i, tm, p, b]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envFB hP r i tm hr hi htm
  have := e.inr [p, b] (by simp [csDims, E.eval, hp, hb])
  simpa using this
include hP in
theorem inrCAND (r c i p b : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hi : i < N + 1)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 1, c, i, 2 + 1 + Lc k N, 1, 0, 8 + p, b]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envCAND hP r c i hr hc hi
  have := e.inr _ (csSumOut_inr N (2 + 1 + Lc k N) (Z.Wfun k N) p b _ _ (by simp) (by simp) hp hb)
  simpa [csSumOut] using this
include hP in
theorem inrZM (r c u v p b : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hu : u < N)
    (hv : v < N) (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 2, c, u, v, hNc N + 1 + Lc k N, 1, 0, 8 + p, b])
      (DN P self N) := by
  obtain ⟨c3, e⟩ := envZM hP r c u v hr hc hu hv
  have := e.inr _ (csSumOut_inr N (hNc N + 1 + Lc k N) (Z.Wfun k N) p b _ _ (by simp) (by simp) hp hb)
  simpa [csSumOut] using this
include hP in
theorem inrGR (r c u w p b : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hu : u < N)
    (hw : w < N) (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 3, c, u, w, hNc N + 1 + Lc k N, 1, 0, 8 + p, b])
      (DN P self N) := by
  obtain ⟨c3, e⟩ := envGR hP r c u w hr hc hu hw
  have := e.inr _ (csSumOut_inr N (hNc N + 1 + Lc k N) (Z.Wfun k N) p b _ _ (by simp) (by simp) hp hb)
  simpa [csSumOut] using this
include hP in
theorem inrNZ (r c d : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hd : d ≤ N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 4, c, 6, d, 2 * Lc k N + 1, 3, Z.Wfun k N - 1])
      (DN P self N) := by
  have env := envBK hP r c hr hc
  have := (berk_inr P N self _ 16 4 _ _ _ _ _ _ N (hNc N) (Lc k N) (Z.Wfun k N)
    (by simp [E.eval]) (by simp) (by simp) (by simp) env).2 (W_pos k N) d hd
  simpa [nzIdx] using this
include hP in
theorem inrNZ2 (r c d sl : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hd : d < N + 1)
    (hsl : sl < 2) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 5, c, d, sl]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envNZ2 hP r c d hr hc hd
  have := e.inr [sl] (by simp [E.eval, hsl])
  simpa using this
include hP in
theorem inrCMP (r a b kd : ℕ) (hr : r < roundSchedule k N + 1) (ha : a < numK k N) (hb : b < numK k N)
    (hkd : kd < 2) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 6, a, b, kd, hNc N, 0]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envCMP hP r a b kd hr ha hb hkd
  have := tree_inr e (hNc N) (by simp) (hNc N) 0 le_rfl (by positivity)
  simpa using this
include hP in
theorem inrSEL (r c : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 7, c, hKc k N, 0]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envSEL hP r c hr hc
  have := tree_inr e (hKc k N) (by simp) (hKc k N) 0 le_rfl (by positivity)
  simpa using this
include hP in
theorem inrST (r i p b : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [1, r, 8, i, hKc k N, 1, 0, 8 + p, b]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envST hP r i hr hi
  have := e.inr _ (csSumOut_inr N (hKc k N) (Z.Wfun k N) p b _ _ (by simp) (by simp) hp hb)
  simpa [csSumOut] using this
include hP in
theorem inrFIN (u v p b : ℕ) (hu : u < N) (hv : v < N) (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) (padN 16 [2, u, v, hNc N + 1 + Lc k N, 1, 0, 8 + p, b]) (DN P self N) := by
  obtain ⟨c3, e⟩ := envFIN hP u v hu hv
  have := e.inr _ (csSumOut_inr N (hNc N + 1 + Lc k N) (Z.Wfun k N) p b _ _ (by simp) (by simp) hp hb)
  simpa [csSumOut] using this
end inr
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem getD_padN (R : ℕ) (l : List ℕ) (i : ℕ) : (padN R l).getD i 0 = l.getD i 0 := by
  simp only [padN, List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := l) (by omega)]
    simp [List.getElem?_replicate]
    split_ifs <;> rfl
@[simp] theorem eval_v_padN (N R : ℕ) (l : List ℕ) (i : ℕ) :
    (E.v i).eval N (padN R l) = l.getD i 0 := by
  simp only [E.eval]; exact getD_padN R l i
@[simp] theorem ev_c (N : ℕ) (σ : List ℕ) (a : ℕ) : (E.c a).eval N σ = a := rfl
@[simp] theorem ev_N (N : ℕ) (σ : List ℕ) : (E.N).eval N σ = N := rfl
@[simp] theorem ev_add (N : ℕ) (σ : List ℕ) (a b : E) : (E.add a b).eval N σ = a.eval N σ + b.eval N σ := rfl
@[simp] theorem ev_sub (N : ℕ) (σ : List ℕ) (a b : E) : (E.sub a b).eval N σ = a.eval N σ - b.eval N σ := rfl
@[simp] theorem ev_mul (N : ℕ) (σ : List ℕ) (a b : E) : (E.mul a b).eval N σ = a.eval N σ * b.eval N σ := rfl
@[simp] theorem ev_div (N : ℕ) (σ : List ℕ) (a b : E) : (E.div a b).eval N σ = a.eval N σ / b.eval N σ := rfl
@[simp] theorem ev_mod (N : ℕ) (σ : List ℕ) (a b : E) : (E.mod a b).eval N σ = a.eval N σ % b.eval N σ := rfl
@[simp] theorem ev_pow2 (N : ℕ) (σ : List ℕ) (a : E) : (E.pow2 a).eval N σ = 2 ^ a.eval N σ := rfl
@[simp] theorem ev_lt (N : ℕ) (σ : List ℕ) (a b c d : E) :
    (E.lt a b c d).eval N σ = if a.eval N σ < b.eval N σ then c.eval N σ else d.eval N σ := rfl
theorem bitOf_pos (z : ℤ) (W b : ℕ) : 0 < bitOf z W b ↔ bitOf z W b = 1 := by
  have := bitOf_le z W b; omega
theorem faBitE_big (k N : ℕ) (σ : List ℕ) (jj c i tm p b m' : E) (hm : N < m'.eval N σ) :
    (faBitE k jj c i tm p b m').eval N σ = 0 := by
  unfold faBitE
  simp only [eval_andE, eval_isEq, eval_isLt, E.eval]
  have : ¬ m'.eval N σ < N + 1 := by omega
  simp [this]
section inputs
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {slf : ℕ} {n m : ℕ} {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
theorem hinBI (hin : InputsV P x slf k BI MO NO n m bib) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ei eu ev ep eb : E),
      ei.eval x.length σ < x.length → eu.eval x.length σ < x.length →
      ev.eval x.length σ < x.length → ep.eval x.length σ < 2 → eb.eval x.length σ < Z.Wfun k x.length →
      ROk P x.length slf ctx R σ (BI ei eu ev ep eb) ∧
      refV P x slf ctx R σ (BI ei eu ev ep eb) =
        bib (ei.eval x.length σ) (eu.eval x.length σ) (ev.eval x.length σ) (ep.eval x.length σ)
          (eb.eval x.length σ) :=
  @InputsV.bi P x slf k BI MO NO n m bib hin
theorem hinMO (hin : InputsV P x slf k BI MO NO n m bib) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval x.length σ ≤ x.length →
      ROk P x.length slf ctx R σ (MO ej) ∧ refV P x slf ctx R σ (MO ej) = decide (ej.eval x.length σ = m) :=
  @InputsV.mo P x slf k BI MO NO n m bib hin
theorem hinNO (hin : InputsV P x slf k BI MO NO n m bib) :
    ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval x.length σ ≤ x.length →
      ROk P x.length slf ctx R σ (NO ej) ∧ refV P x slf ctx R σ (NO ej) = decide (ej.eval x.length σ = n) :=
  @InputsV.no P x slf k BI MO NO n m bib hin
end inputs
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
include hP hin in
theorem valFA (hm : m ≤ x.length) (jj c i tm p b : ℕ) (hjj : jj < 2) (hc : c < numK k x.length)
    (hi : i < x.length + 1) (htm : tm < 4) (hp : p < 2) (hb : b < Z.Wfun k x.length) :
    val P x self (padN 16 [0, 0, jj, c, i, tm, p, b, hNc x.length, 0]) =
      decide (p = 0 ∧ bitOf (faZ k x.length m jj c i tm) (Z.Wfun k x.length) b = 1) := by
  obtain ⟨c3, e⟩ := envFA (N := x.length) hP jj c i tm p b hjj hc hi htm hp hb
  have key := tree_val x e (hNc x.length) (by simp) false (by intro dq; simp [E.eval])
    (fun j => decide (j = m ∧ p = 0 ∧ bitOf (faZ k x.length m jj c i tm) (Z.Wfun k x.length) b = 1))
    (by
      intro j _
      simp only [faS, List.cons_append, List.nil_append, BOk_ite0, bv_ite0]
      by_cases hj : j ≤ x.length
      · rw [faBitE_eval k x.length _ _ _ _ _ _ _ _ (by simp; omega) (by simp; omega)
          (by simp; omega)]
        simp only [eval_v_padN, List.getD_cons_succ, List.getD_cons_zero]
        have hmo := hinMO hin ((0, roundRoot k BI MO NO) :: c3) 16
          (padN 16 [0, 0, jj, c, i, tm, p, b, 0, j]) (.v 9) (by simp; omega)
        simp only [eval_v_padN, List.getD_cons_succ, List.getD_cons_zero] at hmo
        by_cases hpp : 0 < (if p = 0 then bitOf (faZ k x.length j jj c i tm) (Z.Wfun k x.length) b
            else 0)
        · rw [if_pos hpp, if_pos hpp]
          simp only [cpy, BOk, bv]
          refine ⟨⟨hmo.1, hmo.1⟩, ?_⟩
          rw [hmo.2, Bool.or_self]
          apply Bool.eq_iff_iff.2
          simp only [decide_eq_true_eq]
          constructor
          · rintro rfl
            refine ⟨rfl, ?_⟩
            split_ifs at hpp with h0
            · exact ⟨h0, (bitOf_pos _ _ _).1 hpp⟩
            · omega
          · rintro ⟨rfl, _⟩; rfl
        · rw [if_neg hpp, if_neg hpp]
          simp only [BOk, bv, true_and]
          symm
          simp only [decide_eq_false_iff_not, not_and]
          rintro rfl h0 h1
          apply hpp
          rw [if_pos h0, h1]; norm_num
      · rw [faBitE_big k x.length _ _ _ _ _ _ _ _ (by simp; omega)]
        simp only [Nat.lt_irrefl, if_false, BOk, bv, true_and]
        symm
        simp only [decide_eq_false_iff_not, not_and]
        intro h; omega)
  simp only [List.cons_append, List.nil_append] at key
  rw [key]
  simp only [Bool.false_eq_true, if_false]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, _, h⟩; exact h
  · intro h; exact ⟨m, lt_of_lt_of_le (by omega) (N_le_hN x.length), rfl, h⟩
include hP hin in
theorem valRL (hm : m ≤ x.length) (hn : n ≤ x.length) (jj c pol : ℕ) (hjj : jj < 2)
    (hc : c < numK k x.length) (hpol : pol < 2) :
    val P x self (padN 16 [0, 1, jj, c, pol, 2 * hNc x.length, 0]) =
      decide (realB k x.length n m jj c = true ↔ pol = 0) := by
  have hH : x.length + 1 ≤ 2 ^ Nat.clog 2 (x.length + 1) := N_le_hN _
  obtain ⟨c3, e⟩ := envRL (N := x.length) hP jj c pol hjj hc hpol
  have key := tree_val x e (2 * Nat.clog 2 (x.length + 1)) (by simp [E.eval]) false (by intro dq; simp [E.eval])
    (fun z => decide (z / 2 ^ Nat.clog 2 (x.length + 1) = m ∧ z % 2 ^ Nat.clog 2 (x.length + 1) = n ∧
      (realB k x.length n m jj c = true ↔ pol = 0)))
    (by
      intro z _
      simp only [rlS, List.cons_append, List.nil_append, BOk_ite0, bv_ite0]
      simp only [eval_andE, eval_isLt, eval_isEq, ev_div, ev_mod, ev_pow2, ev_add, ev_c, ev_N, eval_hNE, eval_v_padN,
        List.getD_cons_succ, List.getD_cons_zero]
      generalize hA : z / 2 ^ Nat.clog 2 (x.length + 1) = A
      generalize hB : z % 2 ^ Nat.clog 2 (x.length + 1) = Bn
      by_cases hAB : A < x.length + 1 ∧ Bn < x.length + 1
      · have hre := realE_eval k x.length (padN 16 [0, 1, jj, c, pol, 0, z]) (.v 2) (.v 3)
          (E.div (.v 6) (.pow2 hNE)) (E.mod (.v 6) (.pow2 hNE)) (by simp; omega)
          (by simp only [ev_div, ev_mod, ev_pow2, eval_hNE, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero, hA, hB]; omega) (by simp only [ev_div, ev_mod, ev_pow2, eval_hNE, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero, hA, hB]; omega)
        simp only [eval_v_padN, ev_div, ev_mod, ev_pow2, eval_hNE, List.getD_cons_succ, List.getD_cons_zero] at hre
        rw [hre]
        rw [hA, hB]
        have hmo := hinMO hin ((0, roundRoot k BI MO NO) :: c3) 16
          (padN 16 [0, 1, jj, c, pol, 0, z]) (E.div (.v 6) (.pow2 hNE)) (by simp only [ev_div, ev_mod, ev_pow2, eval_hNE, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero, hA, hB]; omega)
        have hno := hinNO hin ((0, roundRoot k BI MO NO) :: c3) 16
          (padN 16 [0, 1, jj, c, pol, 0, z]) (E.mod (.v 6) (.pow2 hNE)) (by simp only [ev_div, ev_mod, ev_pow2, eval_hNE, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero, hA, hB]; omega)
        simp only [eval_v_padN, ev_div, ev_mod, ev_pow2, eval_hNE, List.getD_cons_succ, List.getD_cons_zero, hA, hB] at hmo hno
        simp only [hAB.1, hAB.2, if_true, Nat.zero_lt_one, true_and]
        by_cases hq : (if realB k x.length Bn A jj c = true then 1 else 0) + pol = 1
        · rw [if_pos hq]
          simp only [if_pos (show (0:ℕ) < 1 by omega)]
          simp only [BOk, bv]
          refine ⟨⟨hmo.1, hno.1⟩, ?_⟩
          rw [hmo.2, hno.2]
          apply Bool.eq_iff_iff.2
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hA1, hB1⟩
            refine ⟨hA1, hB1, ?_⟩
            rw [← hA1, ← hB1]
            by_cases h : realB k x.length Bn A jj c = true <;>
              simp only [h, if_true, if_false, true_iff, false_iff, Bool.false_eq_true] at hq ⊢ <;> omega
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rw [if_neg hq]
          simp only [Nat.lt_irrefl, if_false, BOk, bv, true_and]
          symm
          simp only [decide_eq_false_iff_not, not_and]
          rintro rfl rfl h
          apply hq
          by_cases hr : realB k x.length Bn A jj c = true
          · rw [if_pos hr]; have := h.1 hr; omega
          · rw [if_neg hr]
            have : pol ≠ 0 := fun h0 => hr (h.2 h0)
            omega
      · have hfin : (BOk P x.length self ((0, roundRoot k BI MO NO) :: c3) 16
            (padN 16 [0, 1, jj, c, pol, 0, z]) (BBody.const false) ∧
            bv P x self ((0, roundRoot k BI MO NO) :: c3) 16 (padN 16 [0, 1, jj, c, pol, 0, z])
              (BBody.const false) =
            decide (A = m ∧ Bn = n ∧ (realB k x.length n m jj c = true ↔ pol = 0))) := by
          simp only [BOk, bv, true_and]
          symm
          simp only [decide_eq_false_iff_not, not_and]
          intro h1 h2; exfalso; apply hAB; omega
        by_cases h1 : A < x.length + 1
        · have h2 : ¬ Bn < x.length + 1 := fun h2 => hAB ⟨h1, h2⟩
          simp only [h1, h2, if_true, if_false, Nat.lt_irrefl, Nat.zero_lt_one, true_and, false_and]
          exact hfin
        · simp only [h1, if_false, Nat.lt_irrefl, false_and]
          exact hfin)
  simp only [List.cons_append, List.nil_append] at key
  rw [key]
  simp only [Bool.false_eq_true, if_false]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨z, _, _, _, h⟩; exact h
  · intro h
    refine ⟨m * 2 ^ Nat.clog 2 (x.length + 1) + n, ?_, ?_, ?_, h⟩
    · have : m * 2 ^ Nat.clog 2 (x.length + 1) + n < (m + 1) * 2 ^ Nat.clog 2 (x.length + 1) := by nlinarith
      calc _ < (m + 1) * 2 ^ Nat.clog 2 (x.length + 1) := this
        _ ≤ 2 ^ Nat.clog 2 (x.length + 1) * 2 ^ Nat.clog 2 (x.length + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * Nat.clog 2 (x.length + 1)) := by rw [← pow_add]; ring_nf
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega)]
      simp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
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
def vl (P : Prog) (x : List Bool) (self : ℕ) (l : List ℕ) : Bool := val P x self (padN 16 l)
def stIdx (k N r i p b : ℕ) : List ℕ := [1, r, 8, i, hKc k N, 1, 0, 8 + p, b]
theorem ctxFind_rctx1 (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (c3 : List (ℕ × Block)) : ctxFind (rctx k BI MO NO c3) 1 = some (rndBlk k BI) := by
  simp [ctxFind, rctx]
theorem ctxFind_rctx2 (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (c3 : List (ℕ × Block)) : ctxFind (rctx k BI MO NO c3) 2 = some (rndBody k BI) := by
  simp [ctxFind, rctx]
theorem ctxFind_rctx0 (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (c3 : List (ℕ × Block)) : ctxFind (rctx k BI MO NO c3) 0 = some (roundRoot k BI MO NO) := by
  simp [ctxFind, rctx]
theorem ctxFind_root0 (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
    (c3 : List (ℕ × Block)) : ctxFind ((0, roundRoot k BI MO NO) :: c3) 0 = some (roundRoot k BI MO NO) := by
  simp [ctxFind]
theorem csv_congr (f g : ℕ → ℕ → Bool) (W : ℕ) (h : ∀ p < 2, ∀ b < W, f p b = g p b) :
    csv f W = csv g W := by
  unfold csv bvN
  congr 1
  · apply Finset.sum_congr rfl; intro b hb; rw [h 0 (by norm_num) b (Finset.mem_range.1 hb)]
  · apply Finset.sum_congr rfl; intro b hb; rw [h 1 (by norm_num) b (Finset.mem_range.1 hb)]
theorem bvN_divmod' (C W : ℕ) : bvN (fun b => decide (C / 2 ^ b % 2 = 1)) W = C % 2 ^ W := by
  induction W with
  | zero => simp [bvN, Nat.mod_one]
  | succ W ih =>
    rw [bvN, Finset.sum_range_succ, ← bvN, ih, Nat.mod_pow_succ]
    have : C / 2 ^ W % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : C / 2 ^ W % 2 = 1 <;> simp [h] <;> omega
theorem csv_false' (W : ℕ) : csv (fun _ _ => false) W = 0 := by simp [csv, bvN]
theorem csv_bitOf (z : ℤ) (W : ℕ) :
    (csv (fun p b => decide (p = 0 ∧ bitOf z W b = 1)) W : ℤ) ≡ z [ZMOD 2 ^ W] := by
  have h1 : csv (fun p b => decide (p = 0 ∧ bitOf z W b = 1)) W = (z % 2 ^ W).toNat % 2 ^ W := by
    unfold csv
    have e0 : bvN (fun b => decide (0 = 0 ∧ bitOf z W b = 1)) W = (z % 2 ^ W).toNat % 2 ^ W := by
      rw [← bvN_divmod']; simp [bitOf]
    have e1 : bvN (fun b => decide (1 = 0 ∧ bitOf z W b = 1)) W = 0 := by simp [bvN]
    rw [e0, e1, add_zero]
  rw [h1]
  have hnn : 0 ≤ z % 2 ^ W := Int.emod_nonneg _ (by positivity)
  have hlt : z % 2 ^ W < 2 ^ W := Int.emod_lt_of_pos _ (by positivity)
  have : (z % 2 ^ W).toNat < 2 ^ W := by
    have : (((z % 2 ^ W).toNat : ℕ) : ℤ) < 2 ^ W := by rw [Int.toNat_of_nonneg hnn]; exact hlt
    exact_mod_cast this
  rw [Nat.mod_eq_of_lt this]
  push_cast
  rw [Int.toNat_of_nonneg hnn]
  exact Int.mod_modEq z _
theorem csv_one (W : ℕ) (hW : 0 < W) : csv (fun p b => decide (p = 0 ∧ b = 0)) W = 1 := by
  unfold csv bvN
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
include hP in
theorem valFB (r i tm p b : ℕ) (hr : r < roundSchedule k x.length + 1) (hi : i < x.length + 1)
    (htm : tm < 4) (hp : p < 2) (hb : b < Z.Wfun k x.length) :
    vl P x self [1, r, 0, i, tm, p, b] =
      if tm < 2 then (if r = 0 then false
        else vl P x self (stIdx k x.length (r - 1) (if tm = 0 then i else x.length) p b))
      else decide (tm = 2 ∧ p = 0 ∧ b = 0) := by
  obtain ⟨c3, e⟩ := envFB (N := x.length) hP r i tm hr hi htm
  have hd : List.Forall₂ (· < ·) [p, b] ((csDims (wE k)).map (E.eval x.length [])) := by
    simp [csDims, hp, hb]
  have hok : r ≠ 0 → tm < 2 →
      ROk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1] ++ [r, 0, i, tm, p, b]))
        (rST k (.sub (.v 1) (.c 1)) (.lt (.v 4) (.c 1) (.v 3) .N) (.v 5) (.v 6)) ∧
      refV P x self (rctx k BI MO NO c3) 16 (padN 16 ([1] ++ [r, 0, i, tm, p, b]))
        (rST k (.sub (.v 1) (.c 1)) (.lt (.v 4) (.c 1) (.v 3) .N) (.v 5) (.v 6)) =
      vl P x self (stIdx k x.length (r - 1) (if tm = 0 then i else x.length) p b) := by
    intro hr0 htm2
    have := ref_ok P x self (rctx k BI MO NO c3) 16 1 [1] [r, 0, i, tm, p, b] (rndBlk k BI) rfl
      (ctxFind_rctx1 k BI MO NO c3) [8] [.sub (.v 1) (.c 1), .lt (.v 4) (.c 1) (.v 3) .N, hKE k, .c 1,
        .c 0, .add (.c 8) (.v 5), .v 6]
      [r - 1, 8, (if tm = 0 then i else x.length), hKc k x.length, 1, 0, 8 + p, b]
      (by
        simp only [rndBlk, walk, walkL, stLeaf, csSum, List.map, ev_sub, ev_lt, ev_c, ev_N, ev_add,
          eval_hKE, List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
          List.getD_cons_zero]
        by_cases h0 : tm = 0 <;> simp [h0])
      (by
        have := inrST hP (r - 1) (if tm = 0 then i else x.length) p b (by omega)
          (by split_ifs <;> omega) hp hb
        simpa using this)
      (by simp [lexS]; omega)
    simpa [stIdx, vl, rST] using this
  rw [vl, show [1, r, 0, i, tm, p, b] = [1, r, 0, i, tm] ++ [p, b] from rfl]
  by_cases htm2 : tm < 2
  · by_cases hr0 : r = 0
    · have hB : BOk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
          (fbBody k) := by
        simp [fbBody, BOk, htm2, hr0]
      rw [e.hval x rfl [p, b] hd hB]
      simp [fbBody, bv, htm2, hr0]
    · obtain ⟨h1, h2⟩ := hok hr0 htm2
      have hr1 : ¬ r < 1 := by omega
      have hB : BOk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
          (fbBody k) := by
        simp only [fbBody, BOk, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, if_pos htm2, if_neg hr1]
        exact ⟨h1, h1⟩
      rw [e.hval x rfl [p, b] hd hB]
      simp only [fbBody, bv, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, if_pos htm2, if_neg hr1, hr0, if_false]
      simp only [List.cons_append, List.nil_append] at h2
      rw [h2, Bool.or_self]
  · have hB : BOk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 0, i, tm] ++ [p, b]))
        (fbBody k) := by
      simp only [fbBody, BOk, bconst, ev_c, eval_v_padN, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, if_neg htm2]
      split_ifs <;> simp
    rw [e.hval x rfl [p, b] hd hB]
    simp only [fbBody, bv, bconst, ev_c, eval_v_padN, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, if_neg htm2, if_false, eval_andE, eval_isEq]
    by_cases h3 : tm < 3
    · have : tm = 2 := by omega
      subst this
      by_cases hp0 : p = 0 <;> by_cases hb0 : b = 0 <;> simp [hp0, hb0]
    · rw [if_neg h3]; simp; omega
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
@[simp] theorem eval_dotI (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotI LW k).eval N σ = k.eval N σ / (2 * 2 ^ LW.eval N σ) := rfl
@[simp] theorem eval_dotJ (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotJ LW k).eval N σ = k.eval N σ % 2 ^ LW.eval N σ := rfl
@[simp] theorem eval_dotQ (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotQ LW k).eval N σ = k.eval N σ / 2 ^ LW.eval N σ % 2 := rfl
def STok (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (P : Prog) (x : List Bool) (self r : ℕ) : Prop :=
  ∀ i < x.length + 1, (csv (fun p b => vl P x self (stIdx k x.length r i p b)) (Z.Wfun k x.length) : ℤ)
    ≡ stv k B x.length r i [ZMOD 2 ^ Z.Wfun k x.length]
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n)
include hP in
theorem csvFB (r i tm : ℕ) (hr : r < roundSchedule k x.length + 1) (hi : i < x.length + 1)
    (htm : tm < 4) (hst : 0 < r → STok k B P x self (r - 1)) :
    (csv (fun p b => vl P x self [1, r, 0, i, tm, p, b]) (Z.Wfun k x.length) : ℤ) ≡
      fbZ x.length (stv k B x.length (r - 1)) r i tm [ZMOD 2 ^ Z.Wfun k x.length] := by
  have hv := fun p (hp : p < 2) b (hb : b < Z.Wfun k x.length) => valFB hP r i tm p b hr hi htm hp hb
  by_cases htm2 : tm < 2
  · by_cases hr0 : r = 0
    · rw [csv_congr _ (fun _ _ => false) _ (fun p hp b hb => by rw [hv p hp b hb]; simp [htm2, hr0]),
        csv_false']
      subst hr0
      have : tm ≠ 2 := by omega
      simp [fbZ, this]
    · rw [csv_congr _ (fun p b => vl P x self (stIdx k x.length (r - 1)
          (if tm = 0 then i else x.length) p b)) _
          (fun p hp b hb => by rw [hv p hp b hb]; simp [htm2, hr0])]
      refine (hst (by omega) _ (by split_ifs <;> omega)).trans ?_
      have h1 : 1 ≤ r := by omega
      by_cases h0 : tm = 0
      · subst h0; simp [fbZ, h1]
      · have : tm = 1 := by omega
        subst this; simp [fbZ, h1]
  · by_cases h2 : tm = 2
    · rw [csv_congr _ (fun p b => decide (p = 0 ∧ b = 0)) _
          (fun p hp b hb => by rw [hv p hp b hb]; simp [htm2, h2]),
        csv_one _ (W_pos k x.length)]
      subst h2; simp [fbZ]
    · rw [csv_congr _ (fun _ _ => false) _ (fun p hp b hb => by rw [hv p hp b hb]; simp [htm2, h2]),
        csv_false']
      have : tm = 3 := by omega
      subst this; simp [fbZ]
theorem pow_split (L : ℕ) : 2 ^ (2 + 1 + L) = 4 * (2 * 2 ^ L) := by
  rw [show 2 + 1 + L = L + 3 by omega, pow_add]; ring
theorem min_one_eq (r : ℕ) : (if r < 1 then 0 else 1) = min r 1 := by
  split_ifs <;> omega
include hP in
theorem csvCAND {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (hm : m ≤ x.length) (r c i : ℕ) (hr : r < roundSchedule k x.length + 1)
    (hc : c < numK k x.length) (hi : i < x.length + 1) (hst : 0 < r → STok k B P x self (r - 1)) :
    (csv (fun p b => vl P x self [1, r, 1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, b])
      (Z.Wfun k x.length) : ℤ) ≡ candZ k B x.length r c i [ZMOD 2 ^ Z.Wfun k x.length] := by
  obtain ⟨c3, e⟩ := envCAND (N := x.length) hP r c i hr hc hi
  have hWL := W_le_L k x.length
  have key := csDot_val P x self (rctx k BI MO NO c3) 16 5 [1, r, 1, c, i] (.c 2) (lE k) (wE k)
    (fun _ => .c 1) (fun tm p b => rFA (.lt (.v 1) (.c 1) (.c 0) (.c 1)) (.v 3) (.v 4) tm p b)
    (fun tm q b => rFB (.v 4) tm q b) 2 (Lc k x.length) (Z.Wfun k x.length) (by simp) (by simp)
    (by simp) hWL e
    (fun tm p j => vl P x self [0, 0, (if r < 1 then 0 else 1), c, i, tm, p, j, hNc x.length, 0])
    (fun tm q j => vl P x self [1, r, 0, i, tm, q, j]) (fun _ => true)
    (by intro s kk p b _ _ _ _; simp)
    (by
      intro s kk p b hs hkk hp hb hkb _
      have htm : kk / (2 * 2 ^ Lc k x.length) < 4 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_split] at hkk; exact hkk
      have := ref_ok P x self (rctx k BI MO NO c3) 16 0 [] [1, r, 1, c, i, 0, s, kk, 8 + p, b]
        (roundRoot k BI MO NO) rfl (ctxFind_rctx0 k BI MO NO c3) [0, 0]
        [.lt (.v 1) (.c 1) (.c 0) (.c 1), .v 3, .v 4, dotI (lE k) (.v (5 + 2)), .c p,
          dotJ (lE k) (.v (5 + 2)), hNE, .c 0]
        [0, 0, (if r < 1 then 0 else 1), c, i, kk / (2 * 2 ^ Lc k x.length), p,
          kk % 2 ^ Lc k x.length, hNc x.length, 0]
        (by
          simp only [roundRoot, tabBlk, walk, walkL, faLeaf, tree, List.map, ev_lt, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hNE, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero]
          done)
        (by
          have := inrFA (N := x.length) hP (if r < 1 then 0 else 1) c i (kk / (2 * 2 ^ Lc k x.length))
            p (kk % 2 ^ Lc k x.length) (by split_ifs <;> omega) hc hi htm hp (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rFA, vl] using this)
    (by
      intro s kk p b hs hkk hp hb hkb _
      have htm : kk / (2 * 2 ^ Lc k x.length) < 4 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_split] at hkk; exact hkk
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [1, c, i, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [0]
        [.v 4, dotI (lE k) (.v (5 + 2)), dotQ (lE k) (.v (5 + 2)), .sub (.v (5 + 4)) (dotJ (lE k) (.v (5 + 2)))]
        [0, i, kk / (2 * 2 ^ Lc k x.length), kk / 2 ^ Lc k x.length % 2, b - kk % 2 ^ Lc k x.length]
        (by
          simp only [rndBody, walk, walkL, fbLeaf, List.map, ev_sub, eval_dotI, eval_dotQ,
            eval_dotJ, eval_lE, List.cons_append, List.nil_append, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero]
          simp)
        (by
          have := inrFB (N := x.length) hP r i (kk / (2 * 2 ^ Lc k x.length))
            (kk / 2 ^ Lc k x.length % 2) (b - kk % 2 ^ Lc k x.length) hr hi htm
            (Nat.mod_lt _ (by norm_num)) (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rFB, vl] using this)
  have e1 : (fun p b => val P x self (padN 16 ([1, r, 1, c, i] ++ csSumOut (2 + 1 + Lc k x.length) p b)))
      = (fun p b => vl P x self [1, r, 1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut]
  rw [e1] at key
  refine key.trans ?_
  unfold candZ
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
  apply Int.ModEq.sum
  intro tm htm
  rw [Finset.mem_range] at htm
  simp only [if_true]
  apply Int.ModEq.mul
  · rw [csv_congr (fun p j => vl P x self [0, 0, if r < 1 then 0 else 1, c, i, tm, p, j,
        hNc x.length, 0]) (fun p b => decide (p = 0 ∧
        bitOf (faZ k x.length m (if r < 1 then 0 else 1) c i tm) (Z.Wfun k x.length) b = 1)) _
        (fun p hp b hb => valFA hP hin hm _ c i tm p b (by split_ifs <;> omega) hc hi htm hp hb)]
    rw [min_one_eq]
    exact csv_bitOf _ _
  · exact csvFB hP B r i tm hr hi htm hst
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
theorem sum_range_mask {M : Type} [AddCommMonoid M] (K N : ℕ) (hN : N ≤ K) (f : ℕ → M) :
    ∑ i ∈ Finset.range K, (if decide (i < N) = true then f i else 0) = ∑ i ∈ Finset.range N, f i := by
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n)
def CANDok (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (P : Prog) (x : List Bool) (self r c : ℕ) : Prop :=
  ∀ i < x.length + 1,
    (csv (fun p b => vl P x self [1, r, 1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, b])
      (Z.Wfun k x.length) : ℤ) ≡ candZ k B x.length r c i [ZMOD 2 ^ Z.Wfun k x.length]
def zmIdx (k N r c u v p b : ℕ) : List ℕ := [1, r, 2, c, u, v, hNc N + 1 + Lc k N, 1, 0, 8 + p, b]
include hP in
theorem csvZM {bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hin : InputsV P x self k BI MO NO n m bib)
    (hbib : ∀ i u v, i < x.length → u < x.length → v < x.length →
      (csv (bib i u v) (Z.Wfun k x.length) : ℤ) ≡ bintZ B i u v [ZMOD 2 ^ Z.Wfun k x.length])
    (r c u v : ℕ) (hr : r < roundSchedule k x.length + 1)
    (hc : c < numK k x.length) (hu : u < x.length) (hv : v < x.length)
    (hcand : CANDok k B P x self r c) :
    (csv (fun p b => vl P x self (zmIdx k x.length r c u v p b)) (Z.Wfun k x.length) : ℤ) ≡
      zmZ k B x.length r c u v [ZMOD 2 ^ Z.Wfun k x.length] := by
  obtain ⟨c3, e⟩ := envZM (N := x.length) hP r c u v hr hc hu hv
  have hWL := W_le_L k x.length
  have hNh := N_le_hN x.length
  have key := csDot_val P x self (rctx k BI MO NO c3) 16 6 [1, r, 2, c, u, v] hNE (lE k) (wE k)
    (fun i => isLt i .N) (fun i p b => rCAND k (.v 3) i p b)
    (fun i q b => BI i (.v 4) (.v 5) q b) (hNc x.length) (Lc k x.length) (Z.Wfun k x.length)
    (by simp) (by simp) (by simp) hWL e
    (fun i p j => vl P x self [1, r, 1, c, i, 2 + 1 + Lc k x.length, 1, 0, 8 + p, j])
    (fun i q j => bib i u v q j) (fun i => decide (i < x.length))
    (by intro s kk p b _ _ _ _; simp only [lv0, Lc, eval_isLt, eval_dotI, eval_lE, ev_N, decide_eq_true_eq]; split_ifs <;> simp_all)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [2, c, u, v, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [1]
        [.v 3, dotI (lE k) (.v (6 + 2)), hCand k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (6 + 2))]
        [1, c, kk / (2 * 2 ^ Lc k x.length), 2 + 1 + Lc k x.length, 1, 0, 8 + p,
          kk % 2 ^ Lc k x.length]
        (by
          simp only [rndBody, walk, walkL, candLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hCand, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrCAND (N := x.length) hP r c (kk / (2 * 2 ^ Lc k x.length)) p
            (kk % 2 ^ Lc k x.length) hr hc (by omega) hp (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rCAND, vl] using this)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := hinBI hin (rctx k BI MO NO c3) 16 (lv0 16 [1, r, 2, c, u, v] s kk p b)
        (dotI (lE k) (.v (6 + 2))) (.v 4) (.v 5) (dotQ (lE k) (.v (6 + 2)))
        (.sub (.v (6 + 4)) (dotJ (lE k) (.v (6 + 2))))
      simp only [lv0, ev_sub, eval_dotI, eval_dotQ, eval_dotJ, eval_lE, List.cons_append,
        List.nil_append, eval_v_padN, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      exact this hmk hu hv (Nat.mod_lt _ (by norm_num)) (by omega))
  have e1 : (fun p b => val P x self (padN 16 ([1, r, 2, c, u, v] ++
      csSumOut (hNc x.length + 1 + Lc k x.length) p b))) =
      (fun p b => vl P x self (zmIdx k x.length r c u v p b)) := by
    funext p b; simp [vl, csSumOut, zmIdx]
  rw [e1] at key
  refine key.trans ?_
  rw [sum_range_mask _ _ (by omega)]
  unfold zmZ
  apply Int.ModEq.sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact Int.ModEq.mul (hcand i (by omega)) (hbib i u v hi hu hv)
def grIdx (k N r c u w p b : ℕ) : List ℕ := [1, r, 3, c, u, w, hNc N + 1 + Lc k N, 1, 0, 8 + p, b]
include hP in
theorem csvGR (r c u w : ℕ) (hr : r < roundSchedule k x.length + 1)
    (hc : c < numK k x.length) (hu : u < x.length) (hw : w < x.length)
    (hzm : ∀ u v, u < x.length → v < x.length →
      (csv (fun p b => vl P x self (zmIdx k x.length r c u v p b)) (Z.Wfun k x.length) : ℤ) ≡
        zmZ k B x.length r c u v [ZMOD 2 ^ Z.Wfun k x.length]) :
    (csv (fun p b => vl P x self (grIdx k x.length r c u w p b)) (Z.Wfun k x.length) : ℤ) ≡
      grZ k B x.length r c u w [ZMOD 2 ^ Z.Wfun k x.length] := by
  obtain ⟨c3, e⟩ := envGR (N := x.length) hP r c u w hr hc hu hw
  have hWL := W_le_L k x.length
  have hNh := N_le_hN x.length
  have key := csDot_val P x self (rctx k BI MO NO c3) 16 6 [1, r, 3, c, u, w] hNE (lE k) (wE k)
    (fun v => isLt v .N) (fun v p b => rZM k (.v 3) v (.v 4) p b)
    (fun v q b => rZM k (.v 3) v (.v 5) q b) (hNc x.length) (Lc k x.length) (Z.Wfun k x.length)
    (by simp) (by simp) (by simp) hWL e
    (fun v p j => vl P x self (zmIdx k x.length r c v u p j))
    (fun v q j => vl P x self (zmIdx k x.length r c v w q j)) (fun i => decide (i < x.length))
    (by intro s kk p b _ _ _ _; simp only [lv0, Lc, eval_isLt, eval_dotI, eval_lE, ev_N, decide_eq_true_eq]; split_ifs <;> simp_all)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [3, c, u, w, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [2]
        [.v 3, dotI (lE k) (.v (6 + 2)), .v 4, hZ k, .c 1, .c 0, .add (.c 8) (.c p),
          dotJ (lE k) (.v (6 + 2))]
        [2, c, kk / (2 * 2 ^ Lc k x.length), u, hNc x.length + 1 + Lc k x.length, 1, 0, 8 + p,
          kk % 2 ^ Lc k x.length]
        (by
          simp only [rndBody, walk, walkL, zmLeaf, csSum, List.map, ev_add, ev_c, eval_dotI,
            eval_dotJ, eval_lE, eval_hZ, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrZM (N := x.length) hP r c (kk / (2 * 2 ^ Lc k x.length)) u p
            (kk % 2 ^ Lc k x.length) hr hc hmk hu hp (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rZM, vl, zmIdx] using this)
    (by
      intro s kk p b hs hkk hp hb hkb hmk
      simp only [decide_eq_true_eq] at hmk
      have := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [3, c, u, w, 0, s, kk, 8 + p, b]
        (rndBody k BI) rfl (ctxFind_rctx2 k BI MO NO c3) [2]
        [.v 3, dotI (lE k) (.v (6 + 2)), .v 5, hZ k, .c 1, .c 0, .add (.c 8) (dotQ (lE k) (.v (6 + 2))),
          .sub (.v (6 + 4)) (dotJ (lE k) (.v (6 + 2)))]
        [2, c, kk / (2 * 2 ^ Lc k x.length), w, hNc x.length + 1 + Lc k x.length, 1, 0,
          8 + kk / 2 ^ Lc k x.length % 2, b - kk % 2 ^ Lc k x.length]
        (by
          simp only [rndBody, walk, walkL, zmLeaf, csSum, List.map, ev_add, ev_c, ev_sub, eval_dotI,
            eval_dotJ, eval_dotQ, eval_lE, eval_hZ, List.cons_append, List.nil_append, eval_v_padN,
            List.getD_cons_succ, List.getD_cons_zero])
        (by
          have := inrZM (N := x.length) hP r c (kk / (2 * 2 ^ Lc k x.length)) w
            (kk / 2 ^ Lc k x.length % 2) (b - kk % 2 ^ Lc k x.length) hr hc hmk hw
            (Nat.mod_lt _ (by norm_num)) (by omega)
          simpa using this)
        (by simp [lexS])
      simpa [lv0, rZM, vl, zmIdx] using this)
  have e1 : (fun p b => val P x self (padN 16 ([1, r, 3, c, u, w] ++
      csSumOut (hNc x.length + 1 + Lc k x.length) p b))) =
      (fun p b => vl P x self (grIdx k x.length r c u w p b)) := by
    funext p b; simp [vl, csSumOut, grIdx]
  rw [e1] at key
  refine key.trans ?_
  rw [sum_range_mask _ _ (by omega)]
  unfold grZ
  apply Int.ModEq.sum
  intro v hv
  rw [Finset.mem_range] at hv
  exact Int.ModEq.mul (hzm v u hv hu) (hzm v w hv hw)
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
def nzIdxR (k N r c d : ℕ) : List ℕ := [1, r, 4, c, 6, d, 2 * Lc k N + 1, 3, Z.Wfun k N - 1]
section vals
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {x : List Bool}
  {self : ℕ} (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
  {n m : ℕ} (B : Fin m → QMatrix n)
include hP in
theorem valNZ (r c : ℕ) (hr : r < roundSchedule k x.length + 1) (hc : c < numK k x.length)
    (hgr : ∀ u w, u < x.length → w < x.length →
      (csv (fun p b => vl P x self (grIdx k x.length r c u w p b)) (Z.Wfun k x.length) : ℤ) ≡
        grZ k B x.length r c u w [ZMOD 2 ^ Z.Wfun k x.length]) (d : ℕ) (hd : d ≤ x.length) :
    vl P x self (nzIdxR k x.length r c d) =
      decide ((grM k B x.length r c).charpolyRev.coeff d % 2 ^ Z.Wfun k x.length ≠ 0) := by
  have env := envBK (N := x.length) hP r c hr hc
  have key := (berk_val P x self _ 16 4 [1, r, 4, c] .N hNE (lE k) (wE k)
    (fun u w p b => rGR k (.v 3) u w p b) x.length (hNc x.length) (Lc k x.length) (Z.Wfun k x.length)
    (by simp) (by simp) (by simp) (by simp) (by have := N_le_hN x.length; omega)
    (W_le_L k x.length) env (grM k B x.length r c)
    (fun u w p b => vl P x self (grIdx k x.length r c u w p b))
    (by
      intro ctx2 rest eu ev ep eb h1 h2 h3 h4
      have hc2 : ctxFind ([(0, roundRoot k BI MO NO), (1, rndBlk k BI), (2, rndBody k BI),
          (3, .loop (kE k) (bkBlk k))] ++ ctx2) 2 = some (rndBody k BI) := by simp [ctxFind]
      have := ref_ok P x self _ 16 2 [1, r] ([4, c] ++ rest) (rndBody k BI) rfl hc2 [3]
        [.v 3, eu, ev, hZ k, .c 1, .c 0, .add (.c 8) ep, eb]
        [3, c, eu.eval x.length (padN 16 ([1, r, 4, c] ++ rest)),
          ev.eval x.length (padN 16 ([1, r, 4, c] ++ rest)), hNc x.length + 1 + Lc k x.length, 1, 0,
          8 + ep.eval x.length (padN 16 ([1, r, 4, c] ++ rest)),
          eb.eval x.length (padN 16 ([1, r, 4, c] ++ rest))]
        (by
          simp only [rndBody, walk, walkL, grLeaf, csSum, List.map, ev_add, ev_c, eval_hZ,
            List.cons_append, List.nil_append, List.append_assoc, eval_v_padN, List.getD_cons_succ,
            List.getD_cons_zero])
        (by
          have := inrGR (N := x.length) hP r c _ _ _ _ hr hc h1 h2 h3 h4
          simpa using this)
        (by simp [lexS])
      simp only [List.cons_append, List.nil_append, List.append_assoc] at this ⊢
      simpa [rGR, vl, grIdx] using this)
    (fun u w => by simpa [grM] using hgr u w u.isLt w.isLt)).2 (W_pos k x.length) d hd
  simpa [vl, nzIdx, nzIdxR] using key
include hP in
theorem valNZ2 (r c d sl : ℕ) (hr : r < roundSchedule k x.length + 1) (hc : c < numK k x.length)
    (hd : d < x.length + 1) (hsl : sl < 2) :
    vl P x self [1, r, 5, c, d, sl] =
      if sl = 0 then vl P x self (nzIdxR k x.length r c d) else !vl P x self (nzIdxR k x.length r c d) := by
  obtain ⟨c3, e⟩ := envNZ2 (N := x.length) hP r c d hr hc hd
  have rr := ref_ok P x self (rctx k BI MO NO c3) 16 2 [1, r] [5, c, d, sl] (rndBody k BI) rfl
    (ctxFind_rctx2 k BI MO NO c3) [4, 6]
    [.v 3, .v 4, .add (.mul (.c 2) (lE k)) (.c 1), .c 3, .sub (wE k) (.c 1)]
    [4, c, 6, d, 2 * Lc k x.length + 1, 3, Z.Wfun k x.length - 1]
    (by
      simp only [rndBody, walk, walkL, bkBlk, berk, binLeaf, csBin, List.map, ev_add, ev_c, ev_mul,
        ev_sub, eval_lE, eval_wE, List.cons_append, List.nil_append, eval_v_padN,
        List.getD_cons_succ, List.getD_cons_zero])
    (by
      have := inrNZ (N := x.length) hP r c d hr hc (by omega)
      simpa using this)
    (by simp [lexS])
  simp only [List.cons_append, List.nil_append] at rr
  have hd' : List.Forall₂ (· < ·) [sl] ([E.c 2].map (E.eval x.length [])) := by simp [hsl]
  rw [vl, show [1, r, 5, c, d, sl] = [1, r, 5, c, d] ++ [sl] from rfl]
  by_cases h0 : sl = 0
  · subst h0
    have hB : BOk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 5, c, d] ++ [0]))
        (.ite (.v 5) (.c 1) (cpy (rNZ k (.v 3) (.v 4))) (.not (rNZ k (.v 3) (.v 4)))) := by
      simp only [BOk, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, if_pos (show 0 < 1 by norm_num)]
      exact ⟨rr.1, rr.1⟩
    rw [e.hval x rfl [0] hd' hB]
    simp only [bv, cpy, ev_c, eval_v_padN, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, if_pos (show 0 < 1 by norm_num), if_true]
    simp only [rNZ] at rr ⊢
    rw [rr.2, Bool.or_self]; rfl
  · have h1 : sl = 1 := by omega
    subst h1
    have hB : BOk P x.length self (rctx k BI MO NO c3) 16 (padN 16 ([1, r, 5, c, d] ++ [1]))
        (.ite (.v 5) (.c 1) (cpy (rNZ k (.v 3) (.v 4))) (.not (rNZ k (.v 3) (.v 4)))) := by
      simp only [BOk, ev_c, eval_v_padN, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Nat.lt_irrefl, if_false]
      exact rr.1
    rw [e.hval x rfl [1] hd' hB]
    simp only [bv, ev_c, eval_v_padN, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Nat.lt_irrefl, if_false, one_ne_zero]
    simp only [rNZ] at rr ⊢
    rw [rr.2]; rfl
end vals
end Round
end UC
end CommutativeRankNC.Approximation
end


