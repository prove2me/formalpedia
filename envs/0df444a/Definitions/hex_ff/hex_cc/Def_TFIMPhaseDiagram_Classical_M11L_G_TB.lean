-- Prove2me | Definitions.hex_ff.hex_cc.Def_TFIMPhaseDiagram_Classical_M11L_G_TB
-- name    : TFIMPhaseDiagram_Classical_M11L_G_TB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:24.499713+00:00
-- url     : https://prove2.me/theorems/ffccd97f-98c7-5afd-8432-c7ba1fb65001
-- title:
--   Theorem 11 program verification, module G_TB
-- statement:
--   Library module `G_TB` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_91.hex_4d.Def_TFIMPhaseDiagram_Classical_M11L_G_CHMR
import Definitions.hex_dd.hex_3e.Def_TFIMPhaseDiagram_Classical_M11L_MBND
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma tb_T9 (M : ℕ) : T9 M ≤ 363 * M + 152 := by
  unfold T9 T8 T6 T4; omega

lemma time_poly (n : ℕ) (inpf : ℕ → ℝ) (P L : ℕ) (hP : 10000 ≤ P) (hL : 1 ≤ L) (hn : n ≤ P)
    (hM : Mv n inpf ≤ P) (hTT : TTv n inpf ≤ P) (hMS : MSv n inpf ≤ P) (hLL : LLv n inpf ≤ P)
    (hNBK : NBKv n inpf ≤ P) (hRR : RRv n inpf ≤ P * L) (hNA : NAv n inpf ≤ P * L) :
    (Tpro n + (2 + n * (1 + (210 + n * 20))) + 58 + 41 + 26 + 26 + 38 + (2 + n * (1 + 3)) + 2 +
      (2 + n * (1 + 5)) + 6 + (2 + n * (1 + 9)) + 6 +
      (2 + n * (1 + (43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1))) + 7) + Tpost n inpf + 1 ≤ P ^ 7 * L := by
  set M := Mv n inpf with hMdef
  have p1 : 1 ≤ P := by omega
  have pw : ∀ a b : ℕ, a ≤ b → P ^ a ≤ P ^ b := fun a b h => Nat.pow_le_pow_right p1 h
  have q2 := pw 1 2 (by norm_num); have q3 := pw 1 3 (by norm_num); have q4 := pw 1 4 (by norm_num)
  have q23 := pw 2 3 (by norm_num); have q34 := pw 3 4 (by norm_num); have q45 := pw 4 5 (by norm_num)
  have q56 := pw 5 6 (by norm_num); have q46 := pw 4 6 (by norm_num); have q26 := pw 2 6 (by norm_num)
  have o2 := pw 0 2 (by norm_num); have o3 := pw 0 3 (by norm_num); have o4 := pw 0 4 (by norm_num)
  have o5 := pw 0 5 (by norm_num); have q5 := pw 1 5 (by norm_num)
  simp only [pow_one, pow_zero] at q2 q3 q4 q5 o2 o3 o4 o5
  have r7 : 10000 * P ^ 6 ≤ P ^ 7 := by
    calc 10000 * P ^ 6 ≤ P * P ^ 6 := Nat.mul_le_mul_right _ hP
      _ = P ^ 7 := by ring
  
  have hT9 : T9 M ≤ 515 * P := by have := tb_T9 M; omega
  have hTb : Tbody n inpf ≤ 650 * P ^ 2 := by
    unfold Tbody
    have h1 : M * (34 + 11 * n) ≤ P * (34 + 11 * P) := Nat.mul_le_mul hM (by omega)
    linarith
  have hTc : Tche n inpf ≤ 79 * P ^ 3 := by
    unfold Tche
    have h1 : n * (17 + 9 * M) ≤ P * (17 + 9 * P) := Nat.mul_le_mul hn (by omega)
    have h2 : n * (10 + n * (17 + 9 * M)) ≤ P * (10 + P * (17 + 9 * P)) := Nat.mul_le_mul hn (by omega)
    have e : P * (10 + P * (17 + 9 * P)) = 10 * P + 17 * P ^ 2 + 9 * P ^ 3 := by ring
    linarith
  have hCh : Tch n inpf ≤ 1384 * P ^ 3 := by
    unfold Tch
    have h1 : (n + TTv n inpf) * (1 + Tbody n inpf) ≤ (P + P) * (1 + 650 * P ^ 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e : (P + P) * (1 + 650 * P ^ 2) = 2 * P + 1300 * P ^ 3 := by ring
    linarith
  have hJS : TJS n inpf ≤ 1405 * P ^ 4 := by
    unfold TJS TbJS
    have h1 : MSv n inpf * (1 + (Tch n inpf + 18)) ≤ P * (19 + 1384 * P ^ 3) := Nat.mul_le_mul hMS (by omega)
    have e : P * (19 + 1384 * P ^ 3) = 19 * P + 1384 * P ^ 4 := by ring
    linarith
  have hSG : TSG n inpf ≤ 1433 * P ^ 5 := by
    unfold TSG TbSG
    have h1 : LLv n inpf * (1 + (13 + TJS n inpf + 12)) ≤ P * (26 + 1405 * P ^ 4) :=
      Nat.mul_le_mul hLL (by omega)
    have e : P * (26 + 1405 * P ^ 4) = 26 * P + 1405 * P ^ 5 := by ring
    linarith
  have hRH : TRH n inpf ≤ 1446 * P ^ 6 * L := by
    unfold TRH TbRH
    have h1 : RRv n inpf * (1 + (4 + TSG n inpf + 6)) ≤ (P * L) * (11 + 1433 * P ^ 5) :=
      Nat.mul_le_mul hRR (by omega)
    have e : (P * L) * (11 + 1433 * P ^ 5) = 11 * P * L + 1433 * P ^ 6 * L := by ring
    have a1 : P * L ≤ P ^ 6 * L := Nat.mul_le_mul_right _ (by omega)
    have a2 : 1 * 1 ≤ P ^ 6 * L := Nat.mul_le_mul (by omega) hL
    linarith
  have hBZ : TBZ n inpf ≤ 14 * P := by unfold TBZ; omega
  have hBC : TBC n inpf ≤ 38 * P * L := by
    unfold TBC
    have h1 : RRv n inpf * (1 + 35) ≤ (P * L) * 36 := Nat.mul_le_mul_right _ hRR
    have a2 : 1 * 1 ≤ P * L := Nat.mul_le_mul p1 hL
    linarith
  have hSC : TSC n inpf ≤ 27 * P := by unfold TSC; omega
  have hEL : TEL n inpf ≤ 3110 * P ^ 6 * L := by
    unfold TEL TbEL
    have a1 : P * L ≤ P ^ 6 * L := Nat.mul_le_mul_right _ (by omega)
    have a0 : P ≤ P * L := Nat.le_mul_of_pos_right _ hL
    have a2 : 1 * 1 ≤ P ^ 6 * L := Nat.mul_le_mul (by omega) hL
    linarith
  have hMN : TMN n inpf ≤ 1411 * P ^ 4 * L := by
    unfold TMN TbMN
    have h1 : NAv n inpf * (1 + (7 + (Tch n inpf + 1) + 16)) ≤ (P * L) * (25 + 1384 * P ^ 3) :=
      Nat.mul_le_mul hNA (by omega)
    have e : (P * L) * (25 + 1384 * P ^ 3) = 25 * P * L + 1384 * P ^ 4 * L := by ring
    have a1 : P * L ≤ P ^ 4 * L := Nat.mul_le_mul_right _ (by omega)
    have a2 : 1 * 1 ≤ P ^ 4 * L := Nat.mul_le_mul (by omega) hL
    linarith
  have hpost : Tpost n inpf ≤ 4566 * P ^ 6 * L := by
    unfold Tpost
    have a1 : P ^ 4 * L ≤ P ^ 6 * L := Nat.mul_le_mul_right _ (by omega)
    have a2 : 1 * 1 ≤ P ^ 6 * L := Nat.mul_le_mul (by omega) hL
    linarith
  
  have hpre : Tpro n + (2 + n * (1 + (210 + n * 20))) + 58 + 41 + 26 + 26 + 38 + (2 + n * (1 + 3)) + 2 +
      (2 + n * (1 + 5)) + 6 + (2 + n * (1 + 9)) + 6 +
      (2 + n * (1 + (43 + (2 + M * (1 + 38)) + 26 + 1))) + 7 ≤ 1000 * P ^ 2 := by
    unfold Tpro T2 QB0
    have h1 : n * n ≤ P * P := Nat.mul_le_mul hn hn
    have h2 : n * M ≤ P * P := Nat.mul_le_mul hn hM
    have e : P * P = P ^ 2 := by ring
    linarith
  have a2 : 1 * 1 ≤ P ^ 6 * L := Nat.mul_le_mul (by omega) hL
  have a3 : P ^ 2 ≤ P ^ 6 * L := le_trans (by omega) (Nat.le_mul_of_pos_right _ hL)
  have a4 : 10000 * P ^ 6 * L ≤ P ^ 7 * L := Nat.mul_le_mul_right _ r7
  linarith

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma tb_floor_le {y B : ℝ} (hy : y ≤ B) (hB : 0 ≤ B) : (⌊y⌋₊ : ℝ) ≤ B := by
  rcases le_or_gt 0 y with h | h
  · exact (Nat.floor_le h).trans hy
  · rw [Nat.floor_eq_zero.2 (by linarith)]; simpa using hB

lemma tb_ceilg_le {y : ℝ} (hy : 0 ≤ y) : (ceilg y : ℝ) ≤ y + 1 := by
  unfold ceilg
  push_cast
  have h1 := Nat.floor_le hy
  have h2 : (⌊(if (⌊y⌋₊ : ℝ) - y < 0 then (1 : ℝ) else 0)⌋₊ : ℝ) ≤ 1 := by
    split_ifs <;> simp
  linarith

lemma tb_exp2 : Real.exp 2 ≤ 8 := by
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [e]; nlinarith

lemma tb_pk {x : ℝ} (x1 : 1 ≤ x) (a b : ℕ) (h : a ≤ b) : x ^ a ≤ x ^ b := pow_le_pow_right₀ x1 h

lemma tb_g_LL {N R x : ℝ} (x1 : 1 ≤ x) (hN : 0 ≤ N) (hNx : N ≤ x) (R0 : 0 ≤ R) (hR : R ≤ x ^ 2) :
    (((⌊N * R⌋₊ + 1 : ℕ)) : ℝ) ≤ 2 * x ^ 3 := by
  push_cast
  have h1 := Nat.floor_le (mul_nonneg hN R0)
  have h2 : N * R ≤ x * x ^ 2 := mul_le_mul hNx hR R0 (by linarith)
  have := tb_pk x1 0 3 (by norm_num); simp only [pow_zero] at this
  have e : x * x ^ 2 = x ^ 3 := by ring
  linarith

lemma tb_g_Bm {t s nc m L N e x : ℝ} (x1 : 1 ≤ x) (t0 : 0 ≤ t) (ht : t ≤ 2 * x ^ 2) (s0 : 0 ≤ s)
    (hs : s ≤ x ^ 2) (nc0 : 0 ≤ nc) (hnc : nc ≤ 3 * x ^ 3) (m0 : 0 ≤ m) (hm : m ≤ x) (L0 : 0 ≤ L)
    (hL : L ≤ 2 * x ^ 3) (N0 : 0 ≤ N) (hN : N ≤ x) (e0 : 0 < e) (he : e⁻¹ ≤ x) :
    (t + t) * ((t + t + 1) * N + (s + s)) * 4 / e + nc * 30 / e + (nc * nc * nc * 2 / e + 1) * 15 +
      (L + L) * m ≤ 1031 * x ^ 10 := by
  have x0 : 0 ≤ x := by linarith
  have ei0 : 0 < e⁻¹ := inv_pos.2 e0
  have pk := tb_pk x1
  simp only [div_eq_mul_inv]
  have b1 : (t + t) * ((t + t + 1) * N + (s + s)) * 4 * e⁻¹ ≤ 112 * x ^ 10 := by
    have a1 : t + t ≤ 4 * x ^ 2 := by linarith
    have c1 : (t + t + 1) * N ≤ (4 * x ^ 2 + 1) * x := mul_le_mul (by linarith) hN N0 (by positivity)
    have a2 : (t + t + 1) * N + (s + s) ≤ 7 * x ^ 3 := by
      have := pk 2 3 (by norm_num); have := pk 1 3 (by norm_num); simp only [pow_one] at this
      have e : (4 * x ^ 2 + 1) * x = 4 * x ^ 3 + x := by ring
      linarith
    have a20 : 0 ≤ (t + t + 1) * N + (s + s) := by positivity
    have c2 : (t + t) * ((t + t + 1) * N + (s + s)) ≤ (4 * x ^ 2) * (7 * x ^ 3) :=
      mul_le_mul a1 a2 a20 (by positivity)
    have c : (t + t) * ((t + t + 1) * N + (s + s)) * 4 * e⁻¹ ≤ (4 * x ^ 2) * (7 * x ^ 3) * 4 * x :=
      mul_le_mul (by linarith) he ei0.le (by positivity)
    have e : (4 * x ^ 2) * (7 * x ^ 3) * 4 * x = 112 * x ^ 6 := by ring
    have := pk 6 10 (by norm_num)
    linarith
  have b2 : nc * 30 * e⁻¹ ≤ 90 * x ^ 10 := by
    have c : nc * 30 * e⁻¹ ≤ (3 * x ^ 3) * 30 * x := mul_le_mul (by linarith) he ei0.le (by positivity)
    have e : (3 * x ^ 3) * 30 * x = 90 * x ^ 4 := by ring
    have := pk 4 10 (by norm_num); linarith
  have b3 : (nc * nc * nc * 2 * e⁻¹ + 1) * 15 ≤ 825 * x ^ 10 := by
    have c2 : nc * nc ≤ (3 * x ^ 3) * (3 * x ^ 3) := mul_le_mul hnc hnc nc0 (by positivity)
    have c3 : nc * nc * nc ≤ (3 * x ^ 3) * (3 * x ^ 3) * (3 * x ^ 3) :=
      mul_le_mul c2 hnc nc0 (by positivity)
    have c : nc * nc * nc * 2 * e⁻¹ ≤ (3 * x ^ 3) * (3 * x ^ 3) * (3 * x ^ 3) * 2 * x :=
      mul_le_mul (by linarith) he ei0.le (by positivity)
    have e : (3 * x ^ 3) * (3 * x ^ 3) * (3 * x ^ 3) * 2 * x = 54 * x ^ 10 := by ring
    have := pk 0 10 (by norm_num); simp only [pow_zero] at this
    linarith
  have b4 : (L + L) * m ≤ 4 * x ^ 10 := by
    have c : (L + L) * m ≤ (4 * x ^ 3) * x := mul_le_mul (by linarith) hm m0 (by positivity)
    have e : (4 * x ^ 3) * x = 4 * x ^ 4 := by ring
    have := pk 4 10 (by norm_num); linarith
  linarith

lemma tb_g_ms {L e x : ℝ} (x1 : 1 ≤ x) (L0 : 0 ≤ L) (hL : L ≤ 2 * x ^ 3) (e0 : 0 < e) (he : e⁻¹ ≤ x) :
    0 ≤ Real.exp 2 * 16 * L / (e / 100 * (e / 100)) ∧
    Real.exp 2 * 16 * L / (e / 100 * (e / 100)) ≤ 2560000 * x ^ 5 := by
  have x0 : 0 ≤ x := by linarith
  have ei0 : 0 < e⁻¹ := inv_pos.2 e0
  refine ⟨by positivity, ?_⟩
  have eq : Real.exp 2 * 16 * L / (e / 100 * (e / 100)) = Real.exp 2 * 16 * L * 10000 * (e⁻¹ * e⁻¹) := by
    field_simp; ring
  rw [eq]
  have c1 : e⁻¹ * e⁻¹ ≤ x * x := mul_le_mul he he ei0.le x0
  have c0 : Real.exp 2 * 16 ≤ 8 * 16 := by have := tb_exp2; linarith
  have c2 : Real.exp 2 * 16 * L ≤ 8 * 16 * (2 * x ^ 3) :=
    mul_le_mul c0 hL L0 (by norm_num)
  have c2' : Real.exp 2 * 16 * L * 10000 ≤ 8 * 16 * (2 * x ^ 3) * 10000 := by linarith
  have c3 := mul_le_mul c2' c1 (by positivity) (by positivity)
  have e2 : 8 * 16 * (2 * x ^ 3) * 10000 * (x * x) = 2560000 * x ^ 5 := by ring
  linarith

lemma tb_g_TT {R N L MS e x : ℝ} (x1 : 1 ≤ x) (R0 : 0 ≤ R) (hR : R ≤ x ^ 2) (N0 : 0 ≤ N) (hN : N ≤ x)
    (L0 : 0 ≤ L) (hL : L ≤ 2 * x ^ 3) (MS0 : 0 ≤ MS) (hMS : MS ≤ 2600000 * x ^ 5) (e0 : 0 < e)
    (he : e⁻¹ ≤ x) :
    ((⌊Real.log (((R + 1) * N + 1) / (e / (L * MS * 1920))) * 4 * L * N⌋₊ + 1 : ℕ) : ℝ) ≤
      250000000000 * x ^ 16 := by
  have x0 : 0 ≤ x := by linarith
  have ei0 : 0 < e⁻¹ := inv_pos.2 e0
  have pk := tb_pk x1
  push_cast
  rw [div_div_eq_mul_div]
  set A := ((R + 1) * N + 1) * (L * MS * 1920) / e with hA
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have hA' : A ≤ 30000000000 * x ^ 12 := by
    rw [hA, div_eq_mul_inv]
    have c0 : (R + 1) * N ≤ (x ^ 2 + 1) * x := mul_le_mul (by linarith) hN N0 (by positivity)
    have c1 : (R + 1) * N + 1 ≤ 3 * x ^ 3 := by
      have e : (x ^ 2 + 1) * x = x ^ 3 + x := by ring
      have := pk 1 3 (by norm_num); have := pk 0 3 (by norm_num); simp only [pow_one, pow_zero] at *
      linarith
    have c2a : L * MS ≤ (2 * x ^ 3) * (2600000 * x ^ 5) := mul_le_mul hL hMS MS0 (by positivity)
    have c2 : L * MS * 1920 ≤ (2 * x ^ 3) * (2600000 * x ^ 5) * 1920 := by linarith
    have c3 := mul_le_mul c1 c2 (by positivity) (by positivity)
    have c4 := mul_le_mul c3 he ei0.le (by positivity)
    have e : 3 * x ^ 3 * ((2 * x ^ 3) * (2600000 * x ^ 5) * 1920) * x = 29952000000 * x ^ 12 := by ring
    have := pow_nonneg x0 12
    linarith
  have hlog := Real.log_le_self A0
  have d1 : Real.log A * 4 ≤ (30000000000 * x ^ 12) * 4 := by linarith
  have d2 := mul_le_mul d1 hL L0 (by positivity)
  have d3 := mul_le_mul d2 hN N0 (by positivity)
  have e : (30000000000 * x ^ 12) * 4 * (2 * x ^ 3) * x = 240000000000 * x ^ 16 := by ring
  have f := tb_floor_le (d3.trans_eq e) (by positivity)
  have := pk 0 16 (by norm_num); simp only [pow_zero] at this
  linarith

lemma tb_g_NBK {L e x : ℝ} (x1 : 1 ≤ x) (L0 : 0 ≤ L) (hL : L ≤ 2 * x ^ 3) (e0 : 0 < e) (he : e⁻¹ ≤ x) :
    ((⌊(L + L) / (e / 100 / 5)⌋₊ + 2 : ℕ) : ℝ) ≤ 2002 * x ^ 4 := by
  have x0 : 0 ≤ x := by linarith
  have ei0 : 0 < e⁻¹ := inv_pos.2 e0
  push_cast
  have eq : (L + L) / (e / 100 / 5) = (L + L) * 500 * e⁻¹ := by field_simp; ring
  rw [eq]
  have c : (L + L) * 500 * e⁻¹ ≤ (4 * x ^ 3) * 500 * x := mul_le_mul (by linarith) he ei0.le (by positivity)
  have e2 : (4 * x ^ 3) * 500 * x = 2000 * x ^ 4 := by ring
  have f := tb_floor_le (c.trans_eq e2) (by positivity)
  have := tb_pk x1 0 4 (by norm_num); simp only [pow_zero] at this
  linarith

lemma tb_g_RR {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ((ceilg (Real.log (3 / δ) * 16) + ceilg (Real.log (3 / δ) * 16) + 1 : ℕ) : ℝ) ≤
      67 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) := by
  have hlc : Real.log (1 / δ) ≤ (⌈Real.log (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
  have hl1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl3 : Real.log (3 / δ) = Real.log 3 + Real.log (1 / δ) := by
    rw [show (3 : ℝ) / δ = 3 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have l3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have l3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  push_cast
  rw [hl3]
  have := tb_ceilg_le (show 0 ≤ (Real.log 3 + Real.log (1 / δ)) * 16 by positivity)
  linarith

lemma tb_g_NA {δ e x : ℝ} (x1 : 1 ≤ x) (e0 : 0 < e) (he : e⁻¹ ≤ x) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ((⌊Real.log (6 / δ) * 6400 / (e * e)⌋₊ + 1 : ℕ) : ℝ) ≤
      32001 * x ^ 2 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) := by
  have x0 : 0 ≤ x := by linarith
  have ei0 : 0 < e⁻¹ := inv_pos.2 e0
  set c := (⌈Real.log (1 / δ)⌉₊ : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have hlc : Real.log (1 / δ) ≤ c := Nat.le_ceil _
  have hl1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl6 : Real.log (6 / δ) = Real.log 6 + Real.log (1 / δ) := by
    rw [show (6 : ℝ) / δ = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have l6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
  have l6p : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  push_cast
  rw [hl6]
  have eq : (Real.log 6 + Real.log (1 / δ)) * 6400 / (e * e) =
      (Real.log 6 + Real.log (1 / δ)) * 6400 * (e⁻¹ * e⁻¹) := by
    rw [div_eq_mul_inv, mul_inv]
  rw [eq]
  have c1 : e⁻¹ * e⁻¹ ≤ x ^ 2 := by
    have := mul_le_mul he he ei0.le x0
    rw [sq]; exact this
  have c2 : (Real.log 6 + Real.log (1 / δ)) * 6400 ≤ (5 + c) * 6400 := by linarith
  have c3 := mul_le_mul c2 c1 (by positivity) (by positivity)
  have f := tb_floor_le c3 (by positivity)
  have x2 : 1 ≤ x ^ 2 := by have := tb_pk x1 0 2 (by norm_num); simpa using this
  have g0 : (5 + c) * 6400 * x ^ 2 = 32000 * x ^ 2 + 6400 * (x ^ 2 * c) := by ring
  have g1 : x ^ 2 * c ≤ x ^ 2 * c := le_rfl
  have g2 : 0 ≤ x ^ 2 * c := mul_nonneg (by positivity) c0
  have g3 : 32001 * x ^ 2 * (1 + c) = 32001 * x ^ 2 + 32001 * (x ^ 2 * c) := by ring
  linarith

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Params
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma tb_stats (hn : 0 < n) (hε : 0 < ε) (x : ℝ)
    (hx : x = 1 + n + maxEntry J + maxField h + maxField η + ε⁻¹) :
    (n : ℝ) ≤ x ∧ 1 ≤ x ∧ ε⁻¹ ≤ x ∧
    0 ≤ rnv n (inp J h η ε δ q) ∧ rnv n (inp J h η ε δ q) ≤ x ^ 2 ∧
    0 ≤ setav n (inp J h η ε δ q) ∧ setav n (inp J h η ε δ q) ≤ x ^ 2 ∧
    0 ≤ tcmv n (inp J h η ε δ q) ∧ tcmv n (inp J h η ε δ q) ≤ 2 * x ^ 2 ∧
    0 ≤ ncv n (inp J h η ε δ q) ∧ ncv n (inp J h η ε δ q) ≤ 3 * x ^ 3 ∧
    0 ≤ mfev n (inp J h η ε δ q) ∧ mfev n (inp J h η ε δ q) ≤ x := by
  have hmE : ∀ i j, |J i j| ≤ maxEntry J := fun i j =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => |J i j|) (Set.finite_range _).bddAbove j)
  have mE0 : 0 ≤ maxEntry J := le_trans (abs_nonneg _) (hmE ⟨0, hn⟩ ⟨0, hn⟩)
  have hHe : mfhv n (inp J h η ε δ q) = maxField h := mfhv_eq J h η ε δ q hn
  have hEe : mfev n (inp J h η ε δ q) = maxField η := mfev_eq J h η ε δ q hn
  have H0 : 0 ≤ mfhv n (inp J h η ε δ q) := rmax_nonneg _ _
  have E0 : 0 ≤ mfev n (inp J h η ε δ q) := rmax_nonneg _ _
  have ei0 : 0 < ε⁻¹ := inv_pos.2 hε
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : (n : ℝ) ≤ x := by rw [hx]; rw [← hHe, ← hEe]; linarith
  have x1 : 1 ≤ x := by rw [hx]; rw [← hHe, ← hEe]; linarith
  have x0 : 0 ≤ x := by linarith
  have hei : ε⁻¹ ≤ x := by rw [hx]; rw [← hHe, ← hEe]; linarith
  have hmEx : maxEntry J ≤ x := by rw [hx]; rw [← hHe, ← hEe]; linarith
  have hHx : mfhv n (inp J h η ε δ q) ≤ x := by rw [hx, ← hEe]; linarith
  have hEx : mfev n (inp J h η ε δ q) ≤ x := by rw [hx, ← hHe]; linarith
  have q12 : x ≤ x ^ 2 := by have := tb_pk x1 1 2 (by norm_num); simpa using this
  have hrs : ∀ i < n, rsv n (inp J h η ε δ q) i n ≤ n * maxEntry J := by
    intro i hi
    unfold rsv
    calc ∑ k ∈ Finset.range n, |Jf n (inp J h η ε δ q) i k| ≤ ∑ _k ∈ Finset.range n, maxEntry J :=
          Finset.sum_le_sum fun k hk => by
            rw [Jf_eq J h η ε δ q i k hi (Finset.mem_range.1 hk)]; exact hmE _ _
      _ = n * maxEntry J := by simp
  have R0 : 0 ≤ rnv n (inp J h η ε δ q) := rmax_nonneg _ _
  have hR : rnv n (inp J h η ε δ q) ≤ x ^ 2 := by
    have h1 : rnv n (inp J h η ε δ q) ≤ n * maxEntry J :=
      rmax_le _ _ (mul_nonneg n0 mE0) n hrs
    have h2 : (n : ℝ) * maxEntry J ≤ x * x := mul_le_mul hnx hmEx mE0 x0
    rw [sq]; linarith
  have S0 : 0 ≤ setav n (inp J h η ε δ q) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS : setav n (inp J h η ε δ q) ≤ x ^ 2 := by
    have h1 : setav n (inp J h η ε δ q) ≤ n * mfev n (inp J h η ε δ q) := by
      unfold setav
      calc ∑ k ∈ Finset.range n, |ef n (inp J h η ε δ q) k|
            ≤ ∑ _k ∈ Finset.range n, mfev n (inp J h η ε δ q) :=
            Finset.sum_le_sum fun k hk =>
              le_rmax (fun k => |ef n (inp J h η ε δ q) k|) n k (Finset.mem_range.1 hk)
        _ = n * mfev n (inp J h η ε δ q) := by simp
    have h2 : (n : ℝ) * mfev n (inp J h η ε δ q) ≤ x * x := mul_le_mul hnx hEx E0 x0
    rw [sq]; linarith
  have T0 : 0 ≤ tcmv n (inp J h η ε δ q) := rmax_nonneg _ _
  have hT : tcmv n (inp J h η ε δ q) ≤ 2 * x ^ 2 := by
    have h1 : tcmv n (inp J h η ε δ q) ≤ rnv n (inp J h η ε δ q) + mfhv n (inp J h η ε δ q) := by
      unfold tcmv
      refine rmax_le _ _ (add_nonneg R0 H0) n fun i hi => ?_
      unfold tcv
      have a1 : rsv n (inp J h η ε δ q) i n ≤ rnv n (inp J h η ε δ q) :=
        le_rmax (fun k => rsv n (inp J h η ε δ q) k n) n i hi
      have a2 : |hf n (inp J h η ε δ q) i| ≤ mfhv n (inp J h η ε δ q) :=
        le_rmax (fun k => |hf n (inp J h η ε δ q) k|) n i hi
      have a3 := abs_nonneg (Jf n (inp J h η ε δ q) i i)
      linarith
    linarith
  have nc0 : 0 ≤ ncv n (inp J h η ε δ q) := by
    unfold ncv; exact mul_nonneg n0 (by linarith)
  have hnc : ncv n (inp J h η ε δ q) ≤ 3 * x ^ 3 := by
    unfold ncv
    have h1 : rnv n (inp J h η ε δ q) + mfhv n (inp J h η ε δ q) + mfev n (inp J h η ε δ q) ≤ 3 * x ^ 2 := by
      linarith
    have h2 := mul_le_mul hnx h1 (by linarith) x0
    have e : x * (3 * x ^ 2) = 3 * x ^ 3 := by ring
    linarith
  exact ⟨hnx, x1, hei, R0, hR, S0, hS, T0, hT, nc0, hnc, E0, hEx⟩

lemma tb_params (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℝ)
    (hx : x = 1 + n + maxEntry J + maxField h + maxField η + ε⁻¹) :
    (n : ℝ) ≤ x ∧ 1 ≤ x ∧
    (LLv n (inp J h η ε δ q) : ℝ) ≤ 2 * x ^ 3 ∧
    (Mv n (inp J h η ε δ q) : ℝ) ≤ 1034 * x ^ 10 ∧
    (MSv n (inp J h η ε δ q) : ℝ) ≤ 2600000 * x ^ 5 ∧
    (TTv n (inp J h η ε δ q) : ℝ) ≤ 250000000000 * x ^ 16 ∧
    (NBKv n (inp J h η ε δ q) : ℝ) ≤ 2002 * x ^ 4 ∧
    (RRv n (inp J h η ε δ q) : ℝ) ≤ 67 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) ∧
    (NAv n (inp J h η ε δ q) : ℝ) ≤ 32001 * x ^ 2 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) := by
  obtain ⟨hnx, x1, hei, R0, hR, S0, hS, T0, hT, nc0, hnc, E0, hEx⟩ := tb_stats J h η ε δ q hn hε x hx
  have he : inp J h η ε δ q 1 = ε := eps_eq J h η ε δ q
  have hd : inp J h η ε δ q 2 = δ := inp_del J h η ε δ q
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLL : (LLv n (inp J h η ε δ q) : ℝ) ≤ 2 * x ^ 3 := by
    unfold LLv; exact tb_g_LL x1 n0 hnx R0 hR
  have L0 : (0 : ℝ) ≤ LLv n (inp J h η ε δ q) := Nat.cast_nonneg _
  have hLr : Lr n (inp J h η ε δ q) ≤ 2 * x ^ 3 := hLL
  have Lr0 : 0 ≤ Lr n (inp J h η ε δ q) := L0
  have hM : (Mv n (inp J h η ε δ q) : ℝ) ≤ 1034 * x ^ 10 := by
    unfold Mv
    push_cast
    have hb : Bm n (inp J h η ε δ q) ≤ 1031 * x ^ 10 := by
      unfold Bm; rw [he]
      exact tb_g_Bm x1 T0 hT S0 hS nc0 hnc E0 hEx Lr0 hLr n0 hnx hε hei
    have f := tb_floor_le hb (by positivity)
    have := tb_pk x1 0 10 (by norm_num); simp only [pow_zero] at this
    linarith
  have hmsx := tb_g_ms x1 Lr0 hLr hε hei
  have hMS : (MSv n (inp J h η ε δ q) : ℝ) ≤ 2600000 * x ^ 5 := by
    unfold MSv
    have hm : msx n (inp J h η ε δ q) = Real.exp 2 * 16 * Lr n (inp J h η ε δ q) / (ε / 100 * (ε / 100)) := by
      unfold msx; rw [he]
    rw [hm]
    have := tb_ceilg_le hmsx.1
    have := tb_pk x1 0 5 (by norm_num); simp only [pow_zero] at this
    linarith
  have hTT : (TTv n (inp J h η ε δ q) : ℝ) ≤ 250000000000 * x ^ 16 := by
    unfold TTv epsp; rw [he]
    exact tb_g_TT x1 R0 hR n0 hnx Lr0 hLr (Nat.cast_nonneg _) hMS hε hei
  have hNBK : (NBKv n (inp J h η ε δ q) : ℝ) ≤ 2002 * x ^ 4 := by
    unfold NBKv bwv; rw [he]
    exact tb_g_NBK x1 Lr0 hLr hε hei
  have hRR : (RRv n (inp J h η ε δ q) : ℝ) ≤ 67 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) := by
    unfold RRv CMv cmx; rw [hd]
    exact tb_g_RR hδ hδ1
  have hNA : (NAv n (inp J h η ε δ q) : ℝ) ≤ 32001 * x ^ 2 * (1 + (⌈Real.log (1 / δ)⌉₊ : ℝ)) := by
    unfold NAv; rw [hd, he]
    exact tb_g_NA x1 hε hei hδ hδ1
  exact ⟨hnx, x1, hLL, hM, hMS, hTT, hNBK, hRR, hNA⟩

end Params

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma tb_mono {x y c : ℝ} (k : ℕ) (x1 : 1 ≤ x) (hy : 100000000 * x ≤ y)
    (hc : c ≤ (100000000 : ℝ) ^ k) (hk : k ≤ 16) : c * x ^ k ≤ y ^ 16 := by
  have x0 : 0 ≤ x := by linarith
  have y1 : 1 ≤ y := by linarith
  calc c * x ^ k ≤ (100000000 : ℝ) ^ k * x ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (100000000 * x) ^ k := by rw [mul_pow]
    _ ≤ y ^ k := pow_le_pow_left₀ (by positivity) hy k
    _ ≤ y ^ 16 := pow_le_pow_right₀ y1 hk

lemma tb_final (n : ℕ) (inpf : ℕ → ℝ) (x : ℝ) (c Q : ℕ) (x1 : 1 ≤ x) (hnx : (n : ℝ) ≤ x)
    (hLL : (LLv n inpf : ℝ) ≤ 2 * x ^ 3) (hM : (Mv n inpf : ℝ) ≤ 1034 * x ^ 10)
    (hMS : (MSv n inpf : ℝ) ≤ 2600000 * x ^ 5) (hTT : (TTv n inpf : ℝ) ≤ 250000000000 * x ^ 16)
    (hNBK : (NBKv n inpf : ℝ) ≤ 2002 * x ^ 4) (hRR : (RRv n inpf : ℝ) ≤ 67 * (1 + (c : ℝ)))
    (hNA : (NAv n inpf : ℝ) ≤ 32001 * x ^ 2 * (1 + (c : ℝ)))
    (hQx : 100000000 * x ≤ (Q : ℝ)) (hQx' : (Q : ℝ) < 100000000 * x + 1) :
    (Tpro n + (2 + n * (1 + (210 + n * 20))) + 58 + 41 + 26 + 26 + 38 + (2 + n * (1 + 3)) + 2 +
      (2 + n * (1 + 5)) + 6 + (2 + n * (1 + 9)) + 6 +
      (2 + n * (1 + (43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1))) + 7) +
      Tpost n inpf + 1 ≤ (2 * 100000000) ^ 112 * ⌈x ^ 112⌉₊ * (1 + c) := by
  have x0 : 0 ≤ x := by linarith
  have y1 : (1 : ℝ) ≤ Q := by linarith
  have hQ16 : (Q : ℝ) ≤ (Q : ℝ) ^ 16 := by
    have := pow_le_pow_right₀ y1 (show 1 ≤ 16 by norm_num); simpa using this
  have c0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have bn : n ≤ Q ^ 16 := by
    have : (n : ℝ) ≤ (Q : ℝ) ^ 16 := by linarith
    exact_mod_cast this
  have bM : Mv n inpf ≤ Q ^ 16 := by
    have : (Mv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 := hM.trans (tb_mono 10 x1 hQx (by norm_num) (by norm_num))
    exact_mod_cast this
  have bMS : MSv n inpf ≤ Q ^ 16 := by
    have : (MSv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 := hMS.trans (tb_mono 5 x1 hQx (by norm_num) (by norm_num))
    exact_mod_cast this
  have bLL : LLv n inpf ≤ Q ^ 16 := by
    have : (LLv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 := hLL.trans (tb_mono 3 x1 hQx (by norm_num) (by norm_num))
    exact_mod_cast this
  have bTT : TTv n inpf ≤ Q ^ 16 := by
    have : (TTv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 := hTT.trans (tb_mono 16 x1 hQx (by norm_num) (by norm_num))
    exact_mod_cast this
  have bNBK : NBKv n inpf ≤ Q ^ 16 := by
    have : (NBKv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 := hNBK.trans (tb_mono 4 x1 hQx (by norm_num) (by norm_num))
    exact_mod_cast this
  have h67 : (67 : ℝ) ≤ (Q : ℝ) ^ 16 := by
    have := tb_mono (c := 67) 1 x1 hQx (by norm_num) (by norm_num)
    rw [pow_one] at this
    linarith
  have bRR : RRv n inpf ≤ Q ^ 16 * (1 + c) := by
    have : (RRv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 * (1 + c) :=
      hRR.trans (mul_le_mul_of_nonneg_right h67 (by positivity))
    exact_mod_cast this
  have bNA : NAv n inpf ≤ Q ^ 16 * (1 + c) := by
    have h2 : 32001 * x ^ 2 ≤ (Q : ℝ) ^ 16 := tb_mono 2 x1 hQx (by norm_num) (by norm_num)
    have : (NAv n inpf : ℝ) ≤ (Q : ℝ) ^ 16 * (1 + c) :=
      hNA.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    exact_mod_cast this
  have bP : 10000 ≤ Q ^ 16 := by
    have : (10000 : ℝ) ≤ (Q : ℝ) ^ 16 := by linarith
    exact_mod_cast this
  have hT := time_poly n inpf (Q ^ 16) (1 + c) bP (by omega) bn bM bTT bMS bLL bNBK bRR bNA
  have hQC : Q ^ 112 ≤ (2 * 100000000) ^ 112 * ⌈x ^ 112⌉₊ := by
    have h1 : (Q : ℝ) ≤ 2 * 100000000 * x := by linarith
    have h2 : (Q : ℝ) ^ 112 ≤ (2 * 100000000 * x) ^ 112 := pow_le_pow_left₀ (by positivity) h1 112
    have h3 : x ^ 112 ≤ (⌈x ^ 112⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (Q : ℝ) ^ 112 ≤ (2 * 100000000) ^ 112 * (⌈x ^ 112⌉₊ : ℝ) := by
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    exact_mod_cast h4
  calc _ ≤ (Q ^ 16) ^ 7 * (1 + c) := hT
    _ = Q ^ 112 * (1 + c) := by ring
    _ ≤ (2 * 100000000) ^ 112 * ⌈x ^ 112⌉₊ * (1 + c) := Nat.mul_le_mul_right _ hQC

theorem time_bound : ∃ C d : ℕ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ)
    (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ q : Query n,
    (Tpro n + (2 + n * (1 + (210 + n * 20))) + 58 + 41 + 26 + 26 + 38 + (2 + n * (1 + 3)) + 2 +
      (2 + n * (1 + 5)) + 6 + (2 + n * (1 + 9)) + 6 +
      (2 + n * (1 + (43 + (2 + Mv n (inp J h η ε δ q) * (1 + 38)) + 26 + 1))) + 7) +
      Tpost n (inp J h η ε δ q) + 1 ≤ goalBudget C d J h η ε δ := by
  refine ⟨(2 * 100000000) ^ 112, 112, by positivity, ?_⟩
  intro n hn J h η ε δ hε hε1 hδ hδ1 q
  unfold goalBudget
  generalize hx : (1 + (n : ℝ) + maxEntry J + maxField h + maxField η + ε⁻¹) = x
  obtain ⟨hnx, x1, hLL, hM, hMS, hTT, hNBK, hRR, hNA⟩ := tb_params J h η ε δ q hn hε hδ hδ1 x hx.symm
  have hQx : 100000000 * x ≤ ((⌈100000000 * x⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hQx' : ((⌈100000000 * x⌉₊ : ℕ) : ℝ) < 100000000 * x + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  exact tb_final n (inp J h η ε δ q) x ⌈Real.log (1 / δ)⌉₊ _ x1 hnx hLL hM hMS hTT hNBK hRR hNA hQx hQx'

end TFIMPhaseDiagram.Classical.M11

end
end


