-- Prove2me | Definitions.hex_e6.hex_69.Def_CommutativeRankNC_Approximation_L3_RoundE
-- name    : CommutativeRankNC_Approximation_L3_RoundE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:19.36932+00:00
-- url     : https://prove2.me/theorems/e669ecaa-2f26-5463-8758-4143b2631a0d
-- title:
--   Boosting rounds as a circuit block (part 5): size bounds
-- statement:
--   Polynomial size bounds (`BoundedBy`) for the round component, part 1: all dimension and index expressions of the round block tree are at most $(N+2)^c$ for a constant $c$ depending only on $k$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_64.hex_7c.Def_CommutativeRankNC_Approximation_L3_RoundD
import Definitions.hex_20.hex_9a.Def_CommutativeRankNC_Approximation_ConstC
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
section pb
variable (k N : ℕ) (σ : List ℕ)
theorem pp_mono {a b : ℕ} (h : a ≤ b) : (N + 2) ^ a ≤ (N + 2) ^ b :=
  Nat.pow_le_pow_right (by omega) h
theorem two_pow_le_pp (a : ℕ) : 2 ^ a ≤ (N + 2) ^ a := Nat.pow_le_pow_left (by omega) a
theorem pp_one : N + 2 ≤ (N + 2) ^ 1 := by simp
theorem pp_ge (a : ℕ) (ha : 1 ≤ a) : N + 2 ≤ (N + 2) ^ a := le_trans (pp_one N) (pp_mono N ha)
theorem pp_mul (a b : ℕ) : (N + 2) ^ a * (N + 2) ^ b = (N + 2) ^ (a + b) := (pow_add _ _ _).symm
theorem pp_lt (a : ℕ) : a < (N + 2) ^ a :=
  lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_pp N a)
theorem W_le_pp : Z.Wfun k N ≤ (N + 2) ^ (8 * k + 10) := by
  unfold Z.Wfun
  calc 2 ^ (8 * k + 8) * (N + 2) ^ 2 ≤ (N + 2) ^ (8 * k + 8) * (N + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (two_pow_le_pp N _)
    _ = (N + 2) ^ (8 * k + 10) := by rw [← pow_add]
theorem W_ge2 : N + 2 ≤ Z.Wfun k N ∧ 2 ^ (8 * k + 8) ≤ Z.Wfun k N ∧ (N + 2) * (N + 2) ≤ Z.Wfun k N := by
  unfold Z.Wfun
  have h1 : 1 ≤ 2 ^ (8 * k + 8) := Nat.one_le_two_pow
  have h2 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, Nat.le_mul_of_pos_right _ (by positivity), ?_⟩
  · nlinarith
  · rw [← sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
theorem mx_wE : (wE k).maxv N σ ≤ Z.Wfun k N := by
  obtain ⟨h1, h2, h3⟩ := W_ge2 k N
  have e : 2 ^ (8 * k + 8) * ((N + 2) * (N + 2)) = Z.Wfun k N := by unfold Z.Wfun; ring
  simp only [wE, E.maxv, E.eval, max_le_iff]
  omega
theorem mx_lE : (lE k).maxv N σ ≤ 2 * Z.Wfun k N + 2 :=
  CE.maxv_clogE N σ (wE k) _ (le_trans (mx_wE k N σ) (by omega)) (by rw [eval_wE])
theorem pow_L : 2 ^ Lc k N ≤ 2 * Z.Wfun k N + 1 := CE.two_pow_clog_le _
theorem mx_hNE : hNE.maxv N σ ≤ 2 * N + 4 :=
  CE.maxv_clogE N σ (.add .N (.c 1)) _ (by simp only [E.maxv, E.eval, max_le_iff]; omega)
    (by simp only [E.eval]; omega)
theorem pow_hN : 2 ^ hNc N ≤ 2 * N + 3 := by
  have := CE.two_pow_clog_le (N + 1); simp only [hNc]; omega
theorem pow_L_pp : 2 * 2 ^ Lc k N ≤ (N + 2) ^ (8 * k + 13) := by
  have h1 := pow_L k N; have h2 := W_le_pp k N
  have h3 : (N + 2) ^ (8 * k + 13) = (N + 2) ^ (8 * k + 10) * (N + 2) ^ 3 := by rw [← pow_add]
  have h4 : 2 ^ 3 ≤ (N + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h5 : 1 ≤ (N + 2) ^ (8 * k + 10) := Nat.one_le_pow _ _ (by omega)
  rw [h3]; nlinarith
theorem mx_faBitE (hk : 0 < k) (jj c i tm p b m' : E) (c1 : ℕ) (hc1 : 20 * k + 20 ≤ c1)
    (hjj : jj.maxv N σ ≤ (N + 2) ^ c1) (hc : c.maxv N σ ≤ (N + 2) ^ c1)
    (hi : i.maxv N σ ≤ (N + 2) ^ c1) (htm : tm.maxv N σ ≤ (N + 2) ^ c1)
    (hp : p.maxv N σ ≤ (N + 2) ^ c1) (hb : b.maxv N σ ≤ (N + 2) ^ c1)
    (hm : m'.maxv N σ ≤ (N + 2) ^ c1) :
    (faBitE k jj c i tm p b m').maxv N σ ≤ (N + 2) ^ (c1 + 2) := by
  set K1 := (N + 2) ^ c1 with hK1
  have hK11 : (N + 2) ^ (c1 + 1) = K1 * (N + 2) := pow_succ _ _
  have hK2 : (N + 2) ^ (c1 + 2) = K1 * (N + 2) * (N + 2) := by rw [pow_succ, pow_succ]
  have hNK : N + 2 ≤ K1 := pp_ge N c1 (by omega)
  have hkK : 2 ^ k ≤ K1 := le_trans (two_pow_le_pp N k) (pp_mono N (by omega))
  have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hL2 : 2 * 2 ^ Nat.clog 2 (Z.Wfun k N) ≤ K1 := le_trans (pow_L_pp k N) (pp_mono N (by omega))
  have hK1le : K1 ≤ (N + 2) ^ (c1 + 1) := pp_mono N (by omega)
  have hK1s : 2 * K1 ≤ (N + 2) ^ (c1 + 1) := by rw [hK11]; nlinarith
  have hK12 : (N + 2) ^ (c1 + 2) = (N + 2) ^ (c1 + 1) * (N + 2) := pow_succ _ _
  have hK1s2 : 2 * (N + 2) ^ (c1 + 1) ≤ (N + 2) ^ (c1 + 2) := by rw [hK12]; nlinarith
  have hK1le2 : (N + 2) ^ (c1 + 1) ≤ (N + 2) ^ (c1 + 2) := pp_mono N (by omega)
  have hmL := mx_lE k N σ
  have hWK : 2 * Z.Wfun k N + 2 ≤ K1 := by
    have := W_le_pp k N
    have : 2 * (N + 2) ^ (8 * k + 10) + 2 ≤ (N + 2) ^ (8 * k + 12) := by
      have h3 : (N + 2) ^ (8 * k + 12) = (N + 2) ^ (8 * k + 10) * (N + 2) ^ 2 := by rw [← pow_add]
      have h4 : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h5 : 1 ≤ (N + 2) ^ (8 * k + 10) := Nat.one_le_pow _ _ (by omega)
      rw [h3]; nlinarith
    have : (N + 2) ^ (8 * k + 12) ≤ K1 := pp_mono N (by omega)
    omega
  have emm : (minE m' .N).eval N σ ≤ N := by rw [eval_minE]; simp only [E.eval]; omega
  have mmm : (minE m' .N).maxv N σ ≤ K1 := by
    simp only [minE, E.maxv, max_le_iff]; omega
  have es : (E.add (minE m' .N) (.c 1)).eval N σ ≤ N + 1 := by simp only [E.eval]; omega
  have ms : (E.add (minE m' .N) (.c 1)).maxv N σ ≤ K1 := by
    simp only [E.maxv, E.eval, max_le_iff]; omega
  have mdslot : (E.div c (.add .N (.c 1))).maxv N σ ≤ K1 := by
    simp only [E.maxv, E.eval, max_le_iff]; omega
  have ml : (E.mod c (.add .N (.c 1))).maxv N σ ≤ K1 := by
    simp only [E.maxv, E.eval, max_le_iff]; omega
  have el : (E.mod c (.add .N (.c 1))).eval N σ ≤ N := by
    simp only [E.eval]; have := Nat.mod_lt (c.eval N σ) (show 0 < N + 1 by omega); omega
  have mtup : (E.div (.div c (.add .N (.c 1))) (.c (2 ^ k))).maxv N σ ≤ K1 := by
    simp only [E.maxv, E.eval, max_le_iff] at mdslot ⊢; omega
  have msub : (E.mod (.div c (.add .N (.c 1))) (.c (2 ^ k))).maxv N σ ≤ K1 := by
    simp only [E.maxv, E.eval, max_le_iff] at mdslot ⊢; omega
  have moff0 := CE.maxv_subsetSignSumOffE_poly N σ k (.add (minE m' .N) (.c 1))
    (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
    (.c 0) c1 (by omega) es ms mtup msub (by simp only [E.maxv]; omega)
  have moffi := CE.maxv_subsetSignSumOffE_poly N σ k (.add (minE m' .N) (.c 1))
    (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
    (.add i (.c 1)) (c1 + 1) (by omega) es (le_trans ms hK1le) (le_trans mtup hK1le)
    (le_trans msub hK1le)
    (by have := CE.eval_le_maxv N i σ; simp only [E.maxv, E.eval, max_le_iff]; omega)
  have eoffi := CE.eval_le_maxv N (CE.subsetSignSumOffE k (.add (minE m' .N) (.c 1))
    (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
    (.add i (.c 1))) σ
  have mss := CE.maxv_signSeedE_poly N σ (minE m' .N) (.c 4) c i (c1 + 1) (by omega) (by omega)
    (by simp only [E.eval]; omega) (le_trans mmm hK1le) (by simp only [E.maxv]; omega)
    (le_trans hc hK1le) (le_trans hi hK1le)
  have ess := CE.eval_le_maxv N (CE.signSeedE (minE m' .N) (.c 4) c i) σ
  have mdoff : (CE.eqE (CE.subsetSignSumOffE k (.add (minE m' .N) (.c 1))
      (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
      (.c 0)) (.c k) (.c (k + 1)) (CE.subsetSignSumOffE k (.add (minE m' .N) (.c 1))
      (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
      (.c 0))).maxv N σ ≤ K1 := by
    simp only [CE.eqE, E.maxv, max_le_iff]; omega
  have hbitD := CE.maxv_twosBitE N σ _ (.c k) (lE k) b ((N + 2) ^ (c1 + 2)) (le_trans (le_trans mdoff hK1le) hK1le2)
    (by simp only [E.maxv]; omega) (by omega) (by omega) (by rw [eval_lE]; omega)
  have hmulB : (E.mod c (.add .N (.c 1))).eval N σ * (CE.subsetSignSumOffE k (.add (minE m' .N) (.c 1))
      (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
      (.add i (.c 1))).eval N σ ≤ (N + 2) ^ (c1 + 2) := by
    have h1 := Nat.mul_le_mul el (le_trans eoffi moffi)
    have h2 : N * (N + 2) ^ (c1 + 1) ≤ (N + 2) ^ (c1 + 2) := by
      rw [hK12, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    exact le_trans h1 h2
  have hbitB := CE.maxv_twosBitE N σ (.mul (.mod c (.add .N (.c 1))) (CE.subsetSignSumOffE k
      (.add (minE m' .N) (.c 1))
      (.div (.div c (.add .N (.c 1))) (.c (2 ^ k))) (.mod (.div c (.add .N (.c 1))) (.c (2 ^ k)))
      (.add i (.c 1)))) (.mul (.mod c (.add .N (.c 1))) (.c k)) (lE k) b ((N + 2) ^ (c1 + 2))
    (by
      apply CE.maxv_mul_le _ _ hmulB
      · omega
      · omega)
    (by
      apply CE.maxv_mul_le _ (by simp only [E.maxv]; omega)
      · have h1 : (E.mod c (.add .N (.c 1))).eval N σ * k ≤ (N + 2) * (N + 2) ^ (c1 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (N + 2) * (N + 2) ^ (c1 + 1) = (N + 2) ^ (c1 + 2) := by rw [hK12, mul_comm]
        show (E.mod c (.add .N (.c 1))).eval N σ * (E.c k).eval N σ ≤ _
        exact le_trans h1 (le_of_eq h2)
      · omega)
    (by omega) (by omega) (by rw [eval_lE]; omega)
  have hbitS := CE.maxv_twosBitE N σ (.c 1) (.mul (.c 2) (CE.signSeedE (minE m' .N) (.c 4) c i))
      (lE k) b ((N + 2) ^ (c1 + 2)) (by simp only [E.maxv]; omega)
    (by
      apply CE.maxv_mul_le (by simp only [E.maxv]; omega) (by omega)
      simp only [E.eval]; omega)
    (by omega) (by omega) (by rw [eval_lE]; omega)
  simp only [faBitE, andE, isEq, isLt, CE.eqE, E.maxv, E.eval, max_le_iff] at hbitD hbitB hbitS mmm ⊢
  omega
end pb
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
section pb
variable (k N : ℕ) (σ : List ℕ)
theorem mx_seedPE (s : E) (j e c1 : ℕ) (hs0 : s.eval N σ ≤ N + 1) (hs : s.maxv N σ ≤ (N + 2) ^ c1)
    (hc : 8 * j + e + 4 ≤ c1) : (seedPE s j e).maxv N σ ≤ (N + 2) ^ c1 := by
  have hfc := CE.fieldCard_le_sq N (s.eval N σ) hs0
  have hfd := CE.fieldDegree_lt (s.eval N σ)
  have hpow : 2 ^ (4 * j * fieldDegree (s.eval N σ) + e) ≤ (N + 2) ^ c1 := by
    have h1 : 2 ^ (4 * j * fieldDegree (s.eval N σ) + e) = fieldCard (s.eval N σ) ^ (4 * j) * 2 ^ e := by
      rw [pow_add, CE.fieldCard_eq', ← pow_mul, mul_comm (fieldDegree _)]
    rw [h1]
    calc fieldCard (s.eval N σ) ^ (4 * j) * 2 ^ e ≤ ((N + 2) ^ 2) ^ (4 * j) * (N + 2) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hfc _) (two_pow_le_pp N e)
      _ = (N + 2) ^ (8 * j + e) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (N + 2) ^ c1 := pp_mono N (by omega)
  have hlt := Nat.lt_two_pow_self (n := 4 * j * fieldDegree (s.eval N σ) + e)
  have h4j : 4 * j ≤ (N + 2) ^ c1 := le_trans (pp_lt N (4 * j)).le (pp_mono N (by omega))
  have hr := CE.maxv_rE N σ s ((N + 2) ^ c1) hs (by
    have h4 : (N + 2) ^ 4 ≤ (N + 2) ^ c1 := pp_mono N (by omega)
    have : 2 * (N + 2) ^ 2 + 2 ≤ (N + 2) ^ 4 := by
      have : (N + 2) ^ 4 = (N + 2) ^ 2 * (N + 2) ^ 2 := by ring
      have h2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
      nlinarith
    omega)
  have e1 : (CE.rE s).eval N σ = fieldDegree (s.eval N σ) := CE.eval_rE N σ s
  simp only [seedPE, E.maxv, E.eval, e1, max_le_iff]
  refine ⟨hpow, ⟨by omega, ⟨?_, h4j, hr⟩, by omega⟩⟩
  have : 4 * j * fieldDegree (s.eval N σ) ≤ 4 * j * fieldDegree (s.eval N σ) + e := by omega
  omega
theorem mx_realE (jj c m' n' : E) (c1 : ℕ) (hc1 : 9 * k + 12 ≤ c1)
    (hjj : jj.maxv N σ ≤ (N + 2) ^ c1) (hc : c.maxv N σ ≤ (N + 2) ^ c1)
    (hm : m'.maxv N σ ≤ (N + 2) ^ c1) (hn : n'.maxv N σ ≤ (N + 2) ^ c1) :
    (realE k jj c m' n').maxv N σ ≤ (N + 2) ^ c1 := by
  have hNK : N + 2 ≤ (N + 2) ^ c1 := pp_ge N c1 (by omega)
  have emm : (minE m' .N).eval N σ ≤ N := by rw [eval_minE]; simp only [E.eval]; omega
  have mmm : (minE m' .N).maxv N σ ≤ (N + 2) ^ c1 := by
    simp only [minE, E.maxv, max_le_iff]; omega
  have s1 := mx_seedPE N σ (minE m' .N) 1 0 c1 (by omega) mmm (by omega)
  have s2 := mx_seedPE N σ (.add (minE m' .N) (.c 1)) k k c1 (by simp only [E.eval]; omega)
    (by simp only [E.maxv, E.eval, max_le_iff]; omega) (by omega)
  have enn : (minE n' .N).eval N σ ≤ N := by rw [eval_minE]; simp only [E.eval]; omega
  have mnn : (minE n' .N).maxv N σ ≤ (N + 2) ^ c1 := by
    simp only [minE, E.maxv, max_le_iff]; omega
  simp only [realE, andE, isLt, E.maxv, E.eval, max_le_iff]
  omega
theorem numK_le (hk : 0 < k) : numK k N ≤ (N + 2) ^ (9 * k + 1) := rb_numK_le k N hk
theorem mx_kE (hk : 0 < k) : (kE k).maxv N σ ≤ (N + 2) ^ (9 * k + 8) := by
  have hNK : N + 2 ≤ (N + 2) ^ (9 * k + 8) := pp_ge N _ (by omega)
  have s1 := mx_seedPE N σ .N 1 0 (9 * k + 8) (by simp only [E.eval]; omega)
    (by simp only [E.maxv]; omega) (by omega)
  have s2 := mx_seedPE N σ (.add .N (.c 1)) k k (9 * k + 8) (by simp only [E.eval]; omega)
    (by simp only [E.maxv, E.eval, max_le_iff]; omega) (by omega)
  have hK := numK_le k N hk
  have e2 := eval_seedPE N σ (.add .N (.c 1)) k k
  have hprod : (seedPE (.add .N (.c 1)) k k).eval N σ * (N + 1) ≤ (N + 2) ^ (9 * k + 8) := by
    rw [e2]; simp only [E.eval]
    have : seedCard (N + 1) 4 ^ k * 2 ^ k * (N + 1) ≤ numK k N := le_max_right _ _
    have : (N + 2) ^ (9 * k + 1) ≤ (N + 2) ^ (9 * k + 8) := pp_mono N (by omega)
    omega
  simp only [kE, CE.maxE, E.maxv, E.eval, max_le_iff]
  omega
abbrev PB (k N : ℕ) : ℕ := (N + 2) ^ (20 * k + 20)
theorem pb_ge (_hk : 0 < k) (a : ℕ) (ha : a ≤ 20 * k + 20) : (N + 2) ^ a ≤ PB k N := pp_mono N ha
theorem mx_hKE (hk : 0 < k) : (hKE k).maxv N σ ≤ PB k N := by
  have h1 := mx_kE k N σ hk
  have h2 := numK_le k N hk
  have h3 : 2 * (N + 2) ^ (9 * k + 1) + 2 ≤ (N + 2) ^ (9 * k + 8) := by
    have : (N + 2) ^ (9 * k + 8) = (N + 2) ^ (9 * k + 1) * (N + 2) ^ 7 := by rw [← pow_add]
    have h4 : 2 ^ 7 ≤ (N + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have h5 : 1 ≤ (N + 2) ^ (9 * k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [this]; nlinarith
  have := CE.maxv_clogE N σ (kE k) ((N + 2) ^ (9 * k + 8)) h1 (by rw [eval_kE]; omega)
  exact le_trans this (pb_ge k N hk _ (by omega))
theorem pow_hK (hk : 0 < k) : 4 * 2 ^ hKc k N ≤ PB k N := by
  have h1 := CE.two_pow_clog_le (numK k N)
  have h2 := numK_le k N hk
  have h3 : 4 * (2 * (N + 2) ^ (9 * k + 1) + 1) ≤ (N + 2) ^ (9 * k + 5) := by
    have : (N + 2) ^ (9 * k + 5) = (N + 2) ^ (9 * k + 1) * (N + 2) ^ 4 := by rw [← pow_add]
    have h4 : 2 ^ 4 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h5 : 1 ≤ (N + 2) ^ (9 * k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [this]; nlinarith
  have := pb_ge k N hk (9 * k + 5) (by omega)
  simp only [hKc]; omega
theorem T_le (hk : 0 < k) : roundSchedule k N + 2 ≤ (N + 2) ^ (7 * k + 4) := by
  unfold roundSchedule
  have hlog : Nat.log2 (k * N + 1) ≤ k * N + 1 := by
    have := Nat.log2_le_self (k * N + 1); omega
  have h50 : 50 ^ k ≤ (N + 2) ^ (6 * k) := by
    calc 50 ^ k ≤ (2 ^ 6) ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = 2 ^ (6 * k) := by rw [← pow_mul]
      _ ≤ (N + 2) ^ (6 * k) := two_pow_le_pp N _
  have hkN : k * N + 2 ≤ (N + 2) ^ (k + 1) := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ (N + 2) ^ k := two_pow_le_pp N k
    have : (N + 2) ^ (k + 1) = (N + 2) ^ k * (N + 2) := pow_succ _ _
    rw [this]; nlinarith
  have hA : 2 * 50 ^ k * (Nat.log2 (k * N + 1) + 1) + 2 ≤ 4 * 50 ^ k * (k * N + 2) := by
    have : 1 ≤ 50 ^ k := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hB : 4 * 50 ^ k * (k * N + 2) ≤ (N + 2) ^ 2 * (N + 2) ^ (6 * k) * (N + 2) ^ (k + 1) := by
    have h4 : 4 ≤ (N + 2) ^ 2 := by nlinarith
    exact Nat.mul_le_mul (Nat.mul_le_mul h4 h50) hkN
  have e : (N + 2) ^ 2 * (N + 2) ^ (6 * k) * (N + 2) ^ (k + 1) = (N + 2) ^ (7 * k + 3) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have := pp_mono N (show 7 * k + 3 ≤ 7 * k + 4 by omega)
  omega
theorem mx_tE (hk : 0 < k) : (tE k).maxv N σ ≤ PB k N := by
  have hT := T_le k N hk
  have hP := pb_ge k N hk (7 * k + 4) (by omega)
  have et := eval_tE k N σ
  have hkN : k * N + 2 ≤ (N + 2) ^ (k + 1) := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ (N + 2) ^ k := two_pow_le_pp N k
    have : (N + 2) ^ (k + 1) = (N + 2) ^ k * (N + 2) := pow_succ _ _
    rw [this]; nlinarith
  have hk1 : (N + 2) ^ (k + 1) ≤ (N + 2) ^ (7 * k + 4) := pp_mono N (by omega)
  have h50 : 2 * 50 ^ k ≤ (N + 2) ^ (7 * k + 4) := by
    have : 2 * 50 ^ k ≤ 2 * 50 ^ k * (Nat.log2 (k * N + 1) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold roundSchedule at hT; omega
  have hx : (E.add (E.add (E.mul (E.c k) .N) (E.c 1)) (E.c 1)).maxv N σ ≤ (N + 2) ^ (7 * k + 4) := by
    have := pp_ge N (7 * k + 4) (by omega)
    have hkk : k ≤ (N + 2) ^ (k + 1) := le_trans (le_of_lt Nat.lt_two_pow_self)
      (le_trans (two_pow_le_pp N k) (pp_mono N (by omega)))
    simp only [E.maxv, E.eval, max_le_iff]; omega
  have hc := CE.maxv_clogE N σ (E.add (E.add (E.mul (E.c k) .N) (E.c 1)) (E.c 1)) _ hx
    (by simp only [E.eval]
        have : 2 * (N + 2) ^ (k + 1) + 2 ≤ (N + 2) ^ (7 * k + 4) := by
          have e1 : (N + 2) ^ (7 * k + 4) = (N + 2) ^ (k + 1) * (N + 2) ^ (6 * k + 3) := by
            rw [← pow_add]; ring_nf
          have h3 : 2 ^ 3 ≤ (N + 2) ^ (6 * k + 3) :=
            le_trans (Nat.pow_le_pow_left (by omega) 3) (pp_mono N (by omega))
          have h5 : 1 ≤ (N + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          rw [e1]; nlinarith
        omega)
  have hcl := CE.eval_clogE N σ (E.add (E.add (E.mul (E.c k) .N) (E.c 1)) (E.c 1))
  have hcl2 : Nat.clog 2 ((E.add (E.add (E.mul (E.c k) .N) (E.c 1)) (E.c 1)).eval N σ) ≤
      (E.add (E.add (E.mul (E.c k) .N) (E.c 1)) (E.c 1)).eval N σ :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [tE, log2E, E.maxv, max_le_iff]
  simp only [E.eval] at hcl hcl2 hx
  refine ⟨?_, ⟨by omega, ?_⟩⟩
  · have : (tE k).eval N σ ≤ PB k N := by omega
    exact this
  · simp only [E.eval]; omega
theorem pp_four (hk : 0 < k) : 4 * (N + 2) ^ (8 * k + 10) ≤ PB k N ∧ N + 2 ≤ (N + 2) ^ (8 * k + 10) := by
  have e : (N + 2) ^ (8 * k + 12) = (N + 2) ^ (8 * k + 10) * (N + 2) ^ 2 := by rw [← pow_add]
  have h4 : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 4 * (N + 2) ^ (8 * k + 10) ≤ (N + 2) ^ (8 * k + 12) := by
    rw [e]; have := Nat.mul_le_mul_left ((N + 2) ^ (8 * k + 10)) h4; simp only [Nat.reducePow] at this
    omega
  exact ⟨le_trans h1 (pb_ge k N hk _ (by omega)), pp_ge N _ (by omega)⟩
theorem mxP_wE (hk : 0 < k) : (wE k).maxv N σ ≤ PB k N ∧ Z.Wfun k N ≤ PB k N := by
  have := mx_wE k N σ; have := W_le_pp k N; have := pp_four k N hk; omega
theorem mxP_lE (hk : 0 < k) : (lE k).maxv N σ ≤ PB k N ∧ Lc k N ≤ Z.Wfun k N := by
  have := mx_lE k N σ; have := W_le_pp k N; have := pp_four k N hk
  have := clog_le_W (k := k) (N := N); simp only [Lc]; omega
theorem mxP_hNE (hk : 0 < k) : hNE.maxv N σ ≤ PB k N ∧ hNc N ≤ N + 1 := by
  have := mx_hNE N σ; have := pp_four k N hk
  have h : Nat.clog 2 (N + 1) ≤ N + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [hNc]; omega
theorem pw_hNL (hk : 0 < k) : 4 * 2 ^ (hNc N + 1 + Lc k N) ≤ PB k N := by
  have h1 := pow_hN N; have h2 := pow_L k N; have hW := W_le_pp k N
  have e : 4 * 2 ^ (hNc N + 1 + Lc k N) = 8 * (2 ^ hNc N * 2 ^ Lc k N) := by
    rw [pow_add, pow_add]; ring
  have h3 : 2 ^ hNc N * 2 ^ Lc k N ≤ (2 * N + 3) * (2 * Z.Wfun k N + 1) := Nat.mul_le_mul h1 h2
  have h4 : (2 * N + 3) * (2 * Z.Wfun k N + 1) ≤ (2 * (N + 2)) * (3 * (N + 2) ^ (8 * k + 10)) := by
    have : 1 ≤ Z.Wfun k N := W_pos (k := k) (N := N)
    exact Nat.mul_le_mul (by omega) (by omega)
  have e2 : 8 * ((2 * (N + 2)) * (3 * (N + 2) ^ (8 * k + 10))) = 48 * (N + 2) ^ (8 * k + 11) := by
    rw [pow_succ]; ring
  have h5 : 48 * (N + 2) ^ (8 * k + 11) ≤ (N + 2) ^ (8 * k + 17) := by
    have : (N + 2) ^ (8 * k + 17) = (N + 2) ^ (8 * k + 11) * (N + 2) ^ 6 := by rw [← pow_add]
    have h6 : 2 ^ 6 ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    rw [this]; have := Nat.mul_le_mul_left ((N + 2) ^ (8 * k + 11)) h6
    simp only [Nat.reducePow] at this; omega
  have := pb_ge k N hk (8 * k + 17) (by omega)
  rw [e]; omega
theorem mxP_hZ (hk : 0 < k) : (hZ k).maxv N σ ≤ PB k N := by
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  obtain ⟨h3, h4⟩ := mxP_hNE k N σ hk
  have := mx_lE k N σ; have := mx_hNE N σ; have := W_le_pp k N; have := pp_four k N hk
  simp only [hZ, dotH, E.maxv, E.eval, eval_hNE, eval_lE, max_le_iff]
  simp only [Lc, hNc] at h2 h4
  omega
theorem mxP_hCand (hk : 0 < k) : (hCand k).maxv N σ ≤ PB k N := by
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  have := mx_lE k N σ; have := W_le_pp k N; have := pp_four k N hk
  simp only [hCand, dotH, E.maxv, E.eval, eval_lE, max_le_iff]
  simp only [Lc] at h2
  omega
theorem mxP_2hNE (hk : 0 < k) : (E.mul (.c 2) hNE).maxv N σ ≤ PB k N ∧ 2 ^ (2 * hNc N) ≤ PB k N := by
  obtain ⟨h3, h4⟩ := mxP_hNE k N σ hk
  have := mx_hNE N σ; have := pp_four k N hk; have h1 := pow_hN N
  have h5 : 2 ^ (2 * hNc N) ≤ (2 * N + 3) * (2 * N + 3) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul h1 h1
  have h6 : (2 * N + 3) * (2 * N + 3) ≤ 4 * (N + 2) ^ (8 * k + 10) := by
    have : (N + 2) ^ 2 ≤ (N + 2) ^ (8 * k + 10) := pp_mono N (by omega)
    nlinarith
  simp only [E.maxv, E.eval, eval_hNE, max_le_iff]
  simp only [hNc] at h4 h5 ⊢
  omega
end pb
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
abbrev Kd (k N : ℕ) : ℕ := (N + 2) ^ (20 * k + 21)
abbrev Bm (k N cI : ℕ) : ℕ := (N + 2) ^ (20 * k + 29 + cI)
theorem bm_facts (k N cI : ℕ) :
    2 * PB k N ≤ Kd k N ∧ 16 * Kd k N * (N + 2) ^ cI ≤ Bm k N cI ∧ 16 * Kd k N ≤ Bm k N cI ∧
      16 ≤ Kd k N ∧ (N + 2) ^ (20 * k + 23) ≤ Bm k N cI ∧ 4 * (N + 2) ≤ PB k N := by
  have e1 : Kd k N = PB k N * (N + 2) := pow_succ _ _
  have e2 : Bm k N cI = Kd k N * (N + 2) ^ cI * (N + 2) ^ 8 := by
    simp only [Bm, Kd]; rw [← pow_add, ← pow_add]; ring_nf
  have h8 : 2 ^ 8 ≤ (N + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hc : 1 ≤ (N + 2) ^ cI := Nat.one_le_pow _ _ (by omega)
  have hP : N + 2 ≤ PB k N := pp_ge N _ (by omega)
  have hK1 : 16 * Kd k N * (N + 2) ^ cI ≤ Bm k N cI := by
    rw [e2]; have := Nat.mul_le_mul_left (Kd k N * (N + 2) ^ cI) h8
    simp only [Nat.reducePow] at this
    rw [show 16 * Kd k N * (N + 2) ^ cI = (Kd k N * (N + 2) ^ cI) * 16 by ring]; omega
  have hK16 : 16 ≤ Kd k N := by
    have : 2 ^ 4 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have := pp_mono N (show 4 ≤ 20 * k + 21 by omega)
    simp only [Kd]; simp only [Nat.reducePow] at *; omega
  have hP4 : 4 * (N + 2) ≤ PB k N := by
    have e3 : (N + 2) ^ 3 = (N + 2) * (N + 2) ^ 2 := by ring
    have h4 : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h5 : 4 * (N + 2) ≤ (N + 2) ^ 3 := by
      rw [e3]; have := Nat.mul_le_mul_left (N + 2) h4; simp only [Nat.reducePow] at this; omega
    exact le_trans h5 (pp_mono N (by omega))
  refine ⟨by rw [e1]; nlinarith, hK1, by nlinarith, hK16, pp_mono N (by omega), hP4⟩
section leaves
variable (k N cI : ℕ) (σ : List ℕ) (hk : 0 < k) (hg : ∀ j, σ.getD j 0 < Kd k N) {MO NO : E → BRef}
include hg in
theorem tree_le (t : ℕ) (hE opE : E) (S : E → BBody)
    (hEm : hE.maxv N σ ≤ PB k N) (hE2 : 2 ^ hE.eval N σ ≤ PB k N)
    (hop : opE.maxv N σ ≤ Bm k N cI)
    (hS : ∀ e ∈ BBody.exprs (S (.v (t + 1))), e.maxv N σ ≤ Bm k N cI) :
    ∀ e ∈ BBody.exprs (treeBody t hE opE S), e.maxv N σ ≤ Bm k N cI := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  have g1 := hg t; have g2 := hg (t + 1)
  have hpw : (pw2c (.v t) hE).maxv N σ ≤ Kd k N := by
    have : 2 ^ (E.lt (.v t) hE (.v t) hE).eval N σ ≤ 2 ^ hE.eval N σ := by
      apply Nat.pow_le_pow_right (by norm_num)
      have := eval_minE N σ (.v t) hE; simp only [minE] at this; rw [this]; exact min_le_right _ _
    simp only [pw2c, E.maxv, max_le_iff]
    omega
  simp only [treeBody, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.append_nil,
    List.cons_append, List.nil_append]
  refine ⟨?_, ?_, hS, ?_⟩
  · simp only [E.maxv]; omega
  · simp only [E.maxv]; omega
  · simp only [E.maxv, E.eval, max_le_iff] at hpw ⊢; omega
include hg hk in
theorem fa_le (hMO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (MO a), e.maxv N σ ≤ Bm k N cI) :
    ∀ e ∈ BBody.exprs (treeBody 8 hNE (.c 0) fun j =>
      .ite (.c 0) (faBitE k (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) j) (cpy (MO j)) (.const false)),
      e.maxv N σ ≤ Bm k N cI := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_hNE k N σ hk
  have h3 := pow_hN N
  have hv : ∀ j, (E.v j).maxv N σ ≤ (N + 2) ^ (20 * k + 21) := fun j => (hg j).le
  have hfa := mx_faBitE k N σ hk (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) (.v 9) (20 * k + 21)
    (by omega) (hv 2) (hv 3) (hv 4) (hv 5) (hv 6) (hv 7) (hv 9)
  have hfa' : (faBitE k (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) (.v 9)).maxv N σ ≤ Bm k N cI :=
    le_trans hfa (le_trans (pp_mono N (by omega)) f5)
  apply tree_le k N cI σ hg 8 hNE (.c 0) _ h1 (by rw [eval_hNE]; simp only [hNc] at h3; omega)
    (by simp only [E.maxv]; omega)
  have hm := hMO (.v 9) (by have := hg 9; simp only [E.maxv]; omega)
  simp only [BBody.exprs, cpy, List.forall_mem_cons, List.forall_mem_append, List.append_nil]
  exact ⟨by simp only [E.maxv]; omega, hfa', hm, hm⟩
def LB (N cI k : ℕ) (σ : List ℕ) (b : Block) : Prop :=
  ∀ q dims body, leafAt b q = some (dims, body) → ∀ e ∈ BBody.exprs body, e.maxv N σ ≤ Bm k N cI
theorem rb_body_of_leaf {d dims : List E} {b body : BBody} {q : List ℕ}
    (h : leafAt (.leaf d b) q = some (dims, body)) : body = b := by
  cases q <;> simp [leafAt] at h; exact h.2.symm
theorem LB_leaf {N cI k : ℕ} {σ : List ℕ} {d : List E} {b : BBody}
    (h : ∀ e ∈ BBody.exprs b, e.maxv N σ ≤ Bm k N cI) : LB N cI k σ (.leaf d b) := by
  intro q dims body hq
  rw [rb_body_of_leaf hq]; exact h
include hg hk in
theorem fa_LB (hMO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (MO a), e.maxv N σ ≤ Bm k N cI) :
    LB N cI k σ (faLeaf k MO) := LB_leaf (fa_le k N cI σ hk hg hMO)
include hg hk in
theorem rl_LB (hMO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (MO a), e.maxv N σ ≤ Bm k N cI)
    (hNO : ∀ a : E, a.maxv N σ ≤ 16 * Kd k N → ∀ e ∈ BRef.exprs (NO a), e.maxv N σ ≤ Bm k N cI) :
    LB N cI k σ (rlLeaf k MO NO) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_hNE k N σ hk
  obtain ⟨h1', h2'⟩ := mxP_2hNE k N σ hk
  have h3 := pow_hN N
  have hv : ∀ j, (E.v j).maxv N σ ≤ (N + 2) ^ (20 * k + 21) := fun j => (hg j).le
  have eK : Kd k N = (N + 2) ^ (20 * k + 21) := rfl
  have g2 := hg 2; have g3 := hg 3; have g4 := hg 4; have g5 := hg 5; have g6 := hg 6
  have mm : (E.div (.v 6) (.pow2 hNE)).maxv N σ ≤ (N + 2) ^ (20 * k + 21) := by
    simp only [E.maxv, E.eval, eval_hNE, max_le_iff]; simp only [hNc] at h3; omega
  have mn : (E.mod (.v 6) (.pow2 hNE)).maxv N σ ≤ (N + 2) ^ (20 * k + 21) := by
    simp only [E.maxv, E.eval, eval_hNE, max_le_iff]; simp only [hNc] at h3; omega
  have hre := mx_realE k N σ (.v 2) (.v 3) (.div (.v 6) (.pow2 hNE)) (.mod (.v 6) (.pow2 hNE))
    (20 * k + 21) (by omega) (hv 2) (hv 3) mm mn
  have hree := CE.eval_le_maxv N (realE k (.v 2) (.v 3) (.div (.v 6) (.pow2 hNE)) (.mod (.v 6) (.pow2 hNE))) σ
  have hmo := hMO (.div (.v 6) (.pow2 hNE)) (by omega)
  have hno := hNO (.mod (.v 6) (.pow2 hNE)) (by omega)
  apply LB_leaf
  apply tree_le k N cI σ hg 5 _ (.c 0) _ h1' (by simp only [E.eval, eval_hNE]; simp only [hNc] at h2'; omega)
    (by simp only [E.maxv]; omega)
  simp only [BBody.exprs, List.forall_mem_cons, List.forall_mem_append, List.append_nil, Nat.reduceAdd]
  refine ⟨by simp only [E.maxv]; omega, ?_, hmo, hno⟩
  simp only [andE, isLt, isEq, CE.eqE, E.maxv, E.eval, eval_hNE, max_le_iff] at mm mn ⊢
  omega
include hg hk in
theorem cmp_LB : LB N cI k σ cmpLeaf := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_hNE k N σ hk
  have h3 := pow_hN N
  have g3 := hg 3; have g4 := hg 4; have g5 := hg 5; have g7 := hg 7
  apply LB_leaf
  apply tree_le k N cI σ hg 6 hNE (.v 5) _ h1 (by rw [eval_hNE]; simp only [hNc] at h3; omega)
    (by simp only [E.maxv]; omega)
  simp only [rNZ2, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.append_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.maxv, E.eval,
    Nat.reduceAdd]
  omega
include hg hk in
theorem sel_LB : LB N cI k σ (selLeaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_hNE k N σ hk
  have h4 := mx_hKE k N σ hk
  have h5 := pow_hK k N hk
  have h6 := mx_kE k N σ hk
  have h7 : (N + 2) ^ (9 * k + 8) ≤ PB k N := pb_ge k N hk _ (by omega)
  have g1 := hg 1; have g3 := hg 3; have g5 := hg 5
  simp only [hNc] at h2
  apply LB_leaf
  apply tree_le k N cI σ hg 4 (hKE k) (.c 1) _ h4 (by rw [eval_hKE]; simp only [hKc] at h5; omega)
    (by simp only [E.maxv]; omega)
  simp only [rRL, rCMP, cpy, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.append_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.maxv, E.eval,
    eval_hNE, max_le_iff, Nat.reduceAdd]
  omega
include hg hk in
theorem fb_LB : LB N cI k σ (fbLeaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  have h4 := mx_hKE k N σ hk
  have g1 := hg 1; have g3 := hg 3; have g4 := hg 4; have g5 := hg 5; have g6 := hg 6
  apply LB_leaf
  simp only [fbBody, rST, cpy, bconst, andE, isEq, isLt, CE.eqE, BBody.exprs, BRef.exprs,
    List.forall_mem_cons, List.forall_mem_append,
    List.append_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.maxv, E.eval,
    max_le_iff, true_and]
  omega
include hg hk in
theorem nz2_LB : LB N cI k σ (nz2Leaf k) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bm_facts k N cI
  obtain ⟨h1, h2⟩ := mxP_lE k N σ hk
  obtain ⟨h3, h4⟩ := mxP_wE k N σ hk
  have g3 := hg 3; have g4 := hg 4; have g5 := hg 5
  apply LB_leaf
  simp only [rNZ, cpy, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.append_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.maxv, E.eval,
    eval_lE, eval_wE, max_le_iff]
  simp only [Lc] at h2
  omega
end leaves
end Round
end UC
end CommutativeRankNC.Approximation
end


