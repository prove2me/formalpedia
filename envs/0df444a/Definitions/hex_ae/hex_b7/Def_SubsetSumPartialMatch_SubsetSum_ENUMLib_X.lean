-- Prove2me | Definitions.hex_ae.hex_b7.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_X
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_X
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:51:27.458695+00:00
-- url     : https://prove2.me/theorems/aeb7966d-d6e6-50df-b00c-a5ece7dcc908
-- title:
--   ENUM library X: the left and right side passes
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The generic side pass instantiated to the left and the right side of the attempt, with all hypotheses discharged from the value bound $V$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_cc.hex_97.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_K
import Definitions.hex_2f.hex_ac.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_T
import Definitions.hex_ed.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_W
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem hkey_abs_le (Zf : ℕ → ℤ) (Zmax : ℕ) (hZ : ∀ j, |Zf j| ≤ Zmax) (t0 tl b0 bl tc bc : ℕ) :
    |hkey Zf t0 tl b0 bl tc bc| ≤ ((tl + bl) * Zmax : ℕ) := by
  unfold hkey
  have h1 : ∀ (b : ℕ) (hb : 0 < b) (hb3 : b ≤ 3) (c m s : ℕ),
      |∑ j ∈ Finset.range m, val (dig b c j) * Zf (s + j)| ≤ (m * Zmax : ℕ) := by
    intro b hb hb3 c m s
    calc |∑ j ∈ Finset.range m, val (dig b c j) * Zf (s + j)|
        ≤ ∑ j ∈ Finset.range m, |val (dig b c j) * Zf (s + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range m, (Zmax : ℤ) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have := val_abs_le (dig b c j) (by have := dig_lt b c j hb; omega)
          calc |val (dig b c j)| * |Zf (s + j)| ≤ 1 * Zmax :=
                mul_le_mul this (hZ _) (abs_nonneg _) (by norm_num)
            _ = Zmax := one_mul _
      _ = (m * Zmax : ℕ) := by simp
  calc _ ≤ |∑ j ∈ Finset.range tl, val (dig 3 tc j) * Zf (t0 + j)| +
        |∑ j ∈ Finset.range bl, val (dig 2 bc j) * Zf (b0 + j)| := abs_add_le _ _
    _ ≤ ((tl * Zmax : ℕ) : ℤ) + ((bl * Zmax : ℕ) : ℤ) :=
        add_le_add (h1 3 (by norm_num) le_rfl _ _ _) (h1 2 (by norm_num) (by norm_num) _ _ _)
    _ = _ := by push_cast; ring

theorem emod_toNat_lt (x : ℤ) (p : ℕ) (hp : 0 < p) : (x % (p : ℤ)).toNat < p := by
  have h1 := Int.emod_nonneg x (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by exact_mod_cast hp : (0 : ℤ) < p)
  omega

theorem emod_toNat_cast (x : ℤ) (p : ℕ) (hp : 0 < p) : (((x % (p : ℤ)).toNat : ℕ) : ℤ) = x % p := by
  have h1 := Int.emod_nonneg x (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  omega

theorem twOf_le (p q : ℕ) : twOf p q ≤ 1 := by unfold twOf; split_ifs <;> omega

theorem tnz_zero (c : ℕ) : tnz 0 c = 0 := by simp [tnz]

section SIDEL
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem lm_e2 (N ℓ : ℕ) : lmL N ℓ + e2L N ℓ = N / 3 + ℓ := by unfold lmL e2L; omega

theorem q_le_p {p q : ℕ} (hp : 0 < p) (hqp : q ∣ p) : q ≤ p := Nat.le_of_dvd hp hqp

theorem P_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hqp : q ∣ p) : 0 < p / q :=
  Nat.div_pos (q_le_p hp hqp) hq

theorem m7_tnz_zero (tl : ℕ) : tnz tl 0 = 0 := by
  unfold tnz nzd dig; simp

theorem m7_tnz_getD (tl w m : ℕ) : tnz tl ((tcodes tl w).getD m 0) ≤ w := by
  by_cases h : m < (tcodes tl w).length
  · rw [List.getD_eq_getElem _ _ h]
    exact (mem_tcodes.mp (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (by omega), m7_tnz_zero]; exact Nat.zero_le _

theorem m7_tcodes_len (tl w : ℕ) : (tcodes tl w).length ≤ 3 ^ tl :=
  (List.length_filter_le _ _).trans (by simp)

theorem m7_pow3_le (N : ℕ) : 3 ^ (N / 6) ≤ 2 ^ N := by
  calc 3 ^ (N / 6) ≤ 4 ^ (N / 6) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * (N / 6)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem x7h_base (B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) :
    B ≤ B * B ∧ 64 * B ≤ B * B ∧ 64 * (B * B) ≤ B * B * B ∧ 64 * (B * B * B) ≤ V := by
  have e1 : B * 64 ≤ B * B := Nat.mul_le_mul_left B hB
  have e2 : B * B * 64 ≤ B * B * B := Nat.mul_le_mul_left (B * B) hB
  have e3 : B ^ 3 = B * B * B := by ring
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem x7h_zbase (B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) :
    (B : ℤ) ≤ B * B ∧ (64 : ℤ) * B ≤ B * B ∧ (64 : ℤ) * (B * B) ≤ B * B * B ∧
      (64 : ℤ) * (B * B * B) ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3, by exact_mod_cast b4⟩

theorem x7h_kv1 (B V p q t P bf N1 x : ℕ) (a s c : ℤ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V)
    (ha : |a| ≤ B) (has : |a * s| ≤ B * B) (hs : |s| ≤ B) (hc : |c| ≤ B)
    (hp : p ≤ B) (hq : q ≤ B) (ht : t ≤ B) (hP : P ≤ B) (hbf : bf ≤ B * B + B) (hN1 : N1 ≤ B)
    (hx : x ≤ B) :
    |a| + |s| + |a * s| + |c| + p + q + t * P + t + P + bf * N1 + N1 + x ≤ (V : ℤ) := by
  obtain ⟨z1, z2, z3, z4⟩ := x7h_zbase B V hB hV
  have tP : (t : ℤ) * P ≤ B * B := by exact_mod_cast Nat.mul_le_mul ht hP
  have bN : (bf : ℤ) * N1 ≤ B * B * B + B * B := by
    have h := Nat.mul_le_mul hbf hN1
    have e : (B * B + B) * B = B * B * B + B * B := by ring
    rw [e] at h; exact_mod_cast h
  have cp : (p : ℤ) ≤ B := by exact_mod_cast hp
  have cq : (q : ℤ) ≤ B := by exact_mod_cast hq
  have ct : (t : ℤ) ≤ B := by exact_mod_cast ht
  have cP : (P : ℤ) ≤ B := by exact_mod_cast hP
  have cN : (N1 : ℤ) ≤ B := by exact_mod_cast hN1
  have cx : (x : ℤ) ≤ B := by exact_mod_cast hx
  linarith only [ha, has, hs, hc, cp, cq, ct, cP, cN, cx, tP, bN, z1, z2, z3, z4]

theorem x7h_kv2 (B V p q t gm gw P P2 af bb x N1 N2 tw : ℕ) (a s c : ℤ) (hB : 64 ≤ B)
    (hV : 64 * B ^ 3 ≤ V) (ha : |a| ≤ B) (has : |a * s| ≤ B * B) (hs : |s| ≤ B)
    (hc : |c| ≤ B * B + B) (hp : p ≤ B) (hq : q ≤ B) (ht : t ≤ B) (hgm : gm ≤ 1) (hgw : gw ≤ B)
    (htg : t * gm ≤ gw) (hP : P ≤ B) (hP2 : P2 ≤ 2 * B) (haf : af ≤ B * B + B)
    (hbb : bb ≤ B * B + B) (hx : x ≤ B) (hN1 : N1 ≤ B) (hN2 : N2 ≤ B) (htw : tw ≤ 1) :
    |a| + |s| + |a * s| + |c| + p + q + t + gm + t * gm + gw + |(gw : ℤ) - (t : ℤ) * gm| + P +
      |((gw : ℤ) - (t : ℤ) * gm) * P| + P2 + af + bb + x + N1 + 2 * N2 + 2 + tw ≤ (V : ℤ) := by
  obtain ⟨z1, z2, z3, z4⟩ := x7h_zbase B V hB hV
  have ctg : (t : ℤ) * gm ≤ gw := by exact_mod_cast htg
  have cgw : (gw : ℤ) ≤ B := by exact_mod_cast hgw
  have ctg0 : (0 : ℤ) ≤ (t : ℤ) * gm := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hd0 : (0 : ℤ) ≤ (gw : ℤ) - (t : ℤ) * gm := by linarith only [ctg]
  have cP : (P : ℤ) ≤ B := by exact_mod_cast hP
  have hd1 : |(gw : ℤ) - (t : ℤ) * gm| ≤ B := by
    rw [abs_of_nonneg hd0]; linarith only [ctg0, cgw]
  have hd2 : |((gw : ℤ) - (t : ℤ) * gm) * P| ≤ B * B := by
    rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul (by linarith only [ctg0, cgw]) cP (Int.natCast_nonneg _)
      (Int.natCast_nonneg _)
  have cp : (p : ℤ) ≤ B := by exact_mod_cast hp
  have cq : (q : ℤ) ≤ B := by exact_mod_cast hq
  have ct : (t : ℤ) ≤ B := by exact_mod_cast ht
  have cgm : (gm : ℤ) ≤ 1 := by exact_mod_cast hgm
  have cP2 : (P2 : ℤ) ≤ 2 * B := by exact_mod_cast hP2
  have caf : (af : ℤ) ≤ B * B + B := by exact_mod_cast haf
  have cbb : (bb : ℤ) ≤ B * B + B := by exact_mod_cast hbb
  have cx : (x : ℤ) ≤ B := by exact_mod_cast hx
  have cN1 : (N1 : ℤ) ≤ B := by exact_mod_cast hN1
  have cN2 : (N2 : ℤ) ≤ B := by exact_mod_cast hN2
  have ctw : (tw : ℤ) ≤ 1 := by exact_mod_cast htw
  have cB : (64 : ℤ) ≤ B := by exact_mod_cast hB
  linarith only [ha, has, hs, hc, cp, cq, ct, cgm, ctg, cgw, hd1, cP, hd2, cP2, caf, cbb, cx,
    cN1, cN2, ctw, z1, z2, z3, z4, cB]

theorem x7h_bn (af bb N1 p q X G B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V)
    (haf : af ≤ B * B + B) (hbb : bb ≤ B * B + B) (hN1 : N1 ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hX : X ≤ B) (hG : G ≤ B) :
    (af + bb + 2) * N1 + af + bb + 2 * p + q + 2 + X + G ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  have e1 : (af + bb + 2) * N1 ≤ (2 * (B * B) + 2 * B + 2) * B := Nat.mul_le_mul (by omega) hN1
  have e2 : (2 * (B * B) + 2 * B + 2) * B = 2 * (B * B * B) + 2 * (B * B) + 2 * B := by ring
  omega

theorem x7h_cV (N1 N2 tw cap B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (hN1 : N1 ≤ B)
    (hN2 : N2 ≤ B) (htw : tw ≤ 1) (hcap : cap ≤ B) :
    (N2 + 1) * (N1 + N1 * tw) + cap ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  have e0 : N1 * tw ≤ N1 := (Nat.mul_le_mul_left _ htw).trans_eq (mul_one _)
  have e1 : (N2 + 1) * (N1 + N1 * tw) ≤ (B + 1) * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : (B + 1) * (2 * B) = 2 * (B * B) + 2 * B := by ring
  omega

theorem x7h_N2V (N1 N2 B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (hN1 : N1 ≤ B)
    (hN2 : N2 ≤ B) : N1 + 2 * N2 + 2 ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  omega

theorem x7h_hV (l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F CF GF P t1 c1 t2 c2 PF pb gm
    B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (h1 : 3 ^ l1 ≤ B) (h2 : 2 ^ d1 ≤ B)
    (h3 : 3 ^ l2 ≤ B) (h4 : 2 ^ d2 ≤ B) (hN1 : N1 ≤ B) (hN2 : N2 ≤ B) (hn : n ≤ B)
    (hcn : cap * n ≤ B * B)
    (hc : RF + SF + ZT + TC1 + TC2 + X1F + CF + GF + PF + pb + gm ≤ 4 * B)
    (hZ : Zmax ≤ B) (hnZ : n * Zmax ≤ B) (hP : P ≤ B) (ht1 : t1 ≤ B) (hl1 : l1 ≤ B)
    (hc1 : c1 ≤ B) (hd1 : d1 ≤ B) (ht2 : t2 ≤ B) (hl2 : l2 ≤ B) (hc2 : c2 ≤ B) (hd2 : d2 ≤ B) :
    3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  omega

theorem x7h_hk (Zf : ℕ → ℤ) (Zmax B : ℕ) (hZ : ∀ j, |Zf j| ≤ Zmax) (t0 tl b0 bl tc bc N : ℕ)
    (hs : tl + bl ≤ N) (hNZ : N * Zmax ≤ B) : |hkey Zf t0 tl b0 bl tc bc| ≤ (B : ℤ) := by
  have h2 : (tl + bl) * Zmax ≤ B := le_trans (Nat.mul_le_mul_right _ hs) hNZ
  exact le_trans (hkey_abs_le Zf Zmax hZ t0 tl b0 bl tc bc) (by exact_mod_cast h2)

theorem x7h_hkm (a : ℤ) (α B : ℕ) (ha : |a| ≤ B) (hα : α ≤ B) : |a * (α : ℤ)| ≤ B * B := by
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul ha (by exact_mod_cast hα) (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem x7h_hkmn (a : ℤ) (α B : ℕ) (ha : |a| ≤ B) (hα : α ≤ B) : |a * -(α : ℤ)| ≤ B * B := by
  rw [mul_neg, abs_neg]; exact x7h_hkm a α B ha hα

theorem x7h_absc (α B : ℕ) (hα : α ≤ B) : |(α : ℤ)| ≤ B := by
  rw [Nat.abs_cast]; exact_mod_cast hα

theorem x7h_absn (α B : ℕ) (hα : α ≤ B) : |-(α : ℤ)| ≤ B := by
  rw [abs_neg]; exact x7h_absc α B hα

theorem x7h_absc2 (α B : ℕ) (hα : α ≤ B) : |(α : ℤ)| ≤ B * B + B := by
  have := x7h_absc α B hα
  have h0 : (0 : ℤ) ≤ B * B := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  linarith only [this, h0]

theorem x7h_abs0 (B : ℕ) : |(0 : ℤ)| ≤ B := by rw [abs_zero]; exact Int.natCast_nonneg _

theorem x7h_ατ (α β B : ℕ) (τ : ℤ) (hα : α ≤ B) (hβ : β ≤ B) (hτ : |τ| ≤ B) :
    |(α : ℤ) * τ + β| ≤ B * B + B := by
  have h1 := abs_add_le ((α : ℤ) * τ) β
  have h2 : |(α : ℤ) * τ| ≤ B * B := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hα) hτ (abs_nonneg _) (Int.natCast_nonneg _)
  have h3 := x7h_absc β B hβ
  linarith only [h1, h2, h3]

theorem x7h_xlt (e : ℤ) (p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) : (e % (p : ℤ)).toNat ≤ B :=
  (emod_toNat_lt e p hp).le.trans hpB

theorem x7h_x1 (a : ℤ) (p x : ℕ) (hp : 0 < p) (hx : x = (a % (p : ℤ)).toNat) :
    (a + 0) % (p : ℤ) = x := by
  subst hx; rw [add_zero, emod_toNat_cast _ _ hp]

theorem x7h_x2 (e : ℤ) (p x : ℕ) (hp : 0 < p) (hx : x = (e % (p : ℤ)).toNat) :
    e % (p : ℤ) = x := by
  subst hx; rw [emod_toNat_cast _ _ hp]

theorem x7h_bf (x q t P b : ℕ) (hb : b = x / q + t * P) :
    (x : ℤ) / (q : ℤ) + (t : ℤ) * P = b := by
  subst hb; push_cast; ring

theorem x7h_bfL (x q t P b : ℕ) (ht : t = 0) (hb : b = x / q) :
    (x : ℤ) / (q : ℤ) + (t : ℤ) * P = b := by
  subst ht hb; push_cast; ring

theorem x7h_bfb (b x q t P B : ℕ) (hb : b = x / q + t * P) (hx : x ≤ B) (ht : t ≤ B)
    (hP : P ≤ B) : b ≤ B * B + B := by
  subst hb
  have e1 := Nat.div_le_self x q
  have e2 := Nat.mul_le_mul ht hP
  omega

theorem x7h_bfbL (b x q B : ℕ) (hb : b = x / q) (hx : x ≤ B) : b ≤ B * B + B := by
  subst hb
  have e1 := Nat.div_le_self x q
  have e2 : B ≤ B * B + B := Nat.le_add_left _ _
  omega

theorem x7h_A (w t gm P x q a : ℕ) (hgm : gm = 1) (htw : t ≤ w) (hP0 : 0 < P)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) +
      (((P : ℤ) - ((x / q : ℕ) : ℤ)) % (P : ℤ))).toNat) :
    ((w : ℤ) - (t : ℤ) * gm) * P + ((P : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgm ha
  have h1 : (0 : ℤ) ≤ ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) := by
    have : (t : ℤ) ≤ w := by exact_mod_cast htw
    exact mul_nonneg (by linarith only [this]) (Int.natCast_nonneg _)
  have h2 := Int.emod_nonneg ((P : ℤ) - ((x / q : ℕ) : ℤ)) (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg (add_nonneg h1 h2)]
  push_cast; ring

theorem x7h_B (w t gm P P2 x q a : ℕ) (hgm : gm = 1) (htw : t ≤ w) (hP0 : 0 < P)
    (hP2 : (P2 : ℤ) = (P : ℤ) * 2 - 1)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) +
      (((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ)) % (P : ℤ))).toNat) :
    ((w : ℤ) - (t : ℤ) * gm) * P + ((P2 : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgm ha
  have h1 : (0 : ℤ) ≤ ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) := by
    have : (t : ℤ) ≤ w := by exact_mod_cast htw
    exact mul_nonneg (by linarith only [this]) (Int.natCast_nonneg _)
  have h2 := Int.emod_nonneg ((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ))
    (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg (add_nonneg h1 h2), hP2]
  push_cast; ring

theorem x7h_AL (gw t gm P x q a : ℕ) (hgw : gw = 0) (ht : t = 0) (hP0 : 0 < P)
    (ha : a = (((P : ℤ) - ((x / q : ℕ) : ℤ)) % (P : ℤ)).toNat) :
    ((gw : ℤ) - (t : ℤ) * gm) * P + ((P : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgw ht ha
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0))]
  push_cast; ring

theorem x7h_BL (gw t gm P P2 x q a : ℕ) (hgw : gw = 0) (ht : t = 0) (hP0 : 0 < P)
    (hP2 : (P2 : ℤ) = (P : ℤ) * 2 - 1)
    (ha : a = ((((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ))) % (P : ℤ)).toNat) :
    ((gw : ℤ) - (t : ℤ) * gm) * P + ((P2 : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgw ht ha
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)), hP2]
  push_cast; ring

theorem x7h_afb (a w t P B : ℕ) (r : ℤ)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) + r % (P : ℤ)).toNat) (htw : t ≤ w)
    (hw : w ≤ B) (hP0 : 0 < P) (hP : P ≤ B) : a ≤ B * B + B := by
  subst ha
  have c1 : (t : ℤ) ≤ w := by exact_mod_cast htw
  have c2 : (w : ℤ) ≤ B := by exact_mod_cast hw
  have c3 : (P : ℤ) ≤ B := by exact_mod_cast hP
  have t0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
  have h1 : ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) ≤ B * B :=
    mul_le_mul (by linarith only [c2, t0]) c3 (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 := Int.emod_lt_of_pos r (by exact_mod_cast hP0 : (0 : ℤ) < P)
  apply Int.toNat_le.mpr
  push_cast
  linarith only [h1, h2, c3]

theorem x7h_afbL (a P B : ℕ) (r : ℤ) (ha : a = (r % (P : ℤ)).toNat) (hP0 : 0 < P)
    (hP : P ≤ B) : a ≤ B * B + B := by
  subst ha
  have := x7h_xlt r P B hP0 hP
  have e2 : B ≤ B * B + B := Nat.le_add_left _ _
  omega

theorem x7h_P2 (P B : ℕ) (h : P ≤ B) : P * 2 - 1 ≤ 2 * B := by omega

theorem x7h_P2m1 (P : ℕ) (hP0 : 0 < P) : (((P * 2 - 1 : ℕ)) : ℤ) = (P : ℤ) * 2 - 1 := by
  have : 1 ≤ P * 2 := by omega
  push_cast [Nat.cast_sub this]; ring

theorem x7h_tz0 (c gm : ℕ) : tnz 0 c * gm ≤ 0 := by simp [tnz]

theorem x7h_tz0B (c B : ℕ) : tnz 0 c ≤ B := by simp [tnz]

theorem x7h_tz0e (c : ℕ) : tnz 0 c = 0 := by simp [tnz]

theorem x7h_numsR (N ℓ w p q Zmax B : ℕ) (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6)
    (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hNB : 4 ^ N * 64 * (N + 1) ≤ B)
    (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B) :
    64 ≤ B ∧ N ≤ B ∧ Zmax ≤ B ∧ N * Zmax ≤ B ∧ q ≤ B ∧ p / q ≤ B ∧ 0 < p / q ∧ w ≤ B ∧
      N1R N ℓ w ≤ B ∧ N2R N ℓ w ≤ B ∧ 3 ^ (N / 6) ≤ B ∧ 2 ^ e3R N ℓ ≤ B ∧
      2 ^ e4R N ℓ ≤ B := by
  have hqp' := q_le_p hp hqp
  have hP0 := P_pos hp hq hqp
  have hPp : p / q ≤ p := Nat.div_le_self _ _
  have he4 : e4R N ℓ ≤ N := by unfold e4R; omega
  have he3 : e3R N ℓ ≤ N := by unfold e3R; omega
  have h4N : 4 ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  have hlen := m7_tcodes_len (N / 6) w
  have h3 := m7_pow3_le N
  have h2e3 : 2 ^ e3R N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he3
  have h2e4 : 2 ^ e4R N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he4
  have hN1 : N1R N ℓ w ≤ 4 ^ N := by
    unfold N1R; rw [h4N]; exact Nat.mul_le_mul (hlen.trans h3) h2e3
  have hN2 : N2R N ℓ w ≤ 4 ^ N := by
    unfold N2R; rw [h4N]; exact Nat.mul_le_mul (hlen.trans h3) h2e4
  have h2N4 : 2 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have h4B : 4 ^ N * 64 ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hNB
  have hNle : N + 1 ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hNB
  have hZle : Zmax ≤ B :=
    le_trans (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hZB
  have hNZ : N * Zmax ≤ B := le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hZB
  have h41 := Nat.one_le_pow N 4 (by norm_num)
  have h4le : 4 ^ N ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h4B
  exact ⟨by omega, by omega, hZle, hNZ, hqp'.trans hpB, hPp.trans hpB, hP0, by omega,
    hN1.trans h4le, hN2.trans h4le, (h3.trans h2N4).trans h4le, (h2e3.trans h2N4).trans h4le,
    (h2e4.trans h2N4).trans h4le⟩

theorem x7h_dimsR (N ℓ : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    0 + N / 6 ≤ crR N ℓ ∧ 0 + N / 6 ≤ N ∧ crR N ℓ + e3R N ℓ ≤ N ∧ N / 6 + N / 6 ≤ rmR N ℓ ∧
      N / 6 + N / 6 ≤ N ∧ rmR N ℓ + e4R N ℓ ≤ N ∧
      (∀ j, (0 ≤ j ∧ j < 0 + N / 6 ∨ crR N ℓ ≤ j ∧ j < crR N ℓ + e3R N ℓ) →
        ¬ (N / 6 ≤ j ∧ j < N / 6 + N / 6 ∨ rmR N ℓ ≤ j ∧ j < rmR N ℓ + e4R N ℓ)) ∧
      crR N ℓ ≤ N ∧ e3R N ℓ ≤ N ∧ rmR N ℓ ≤ N ∧ e4R N ℓ ≤ N ∧ N / 6 ≤ N ∧
      N / 6 + e3R N ℓ ≤ N ∧ N / 6 + e4R N ℓ ≤ N := by
  unfold e4R rmR crR e3R
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j h => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem x7h_numsL (N ℓ p q Zmax B : ℕ) (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N)
    (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hNB : 2 ^ N * 64 * (N + 1) ≤ B)
    (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B) :
    64 ≤ B ∧ N ≤ B ∧ Zmax ≤ B ∧ N * Zmax ≤ B ∧ q ≤ B ∧ p / q ≤ B ∧ 0 < p / q ∧
      2 ^ lmL N ℓ ≤ B ∧ 2 ^ e2L N ℓ ≤ B := by
  have hqp' := q_le_p hp hqp
  have hP0 := P_pos hp hq hqp
  have hPp : p / q ≤ p := Nat.div_le_self _ _
  have hlm : lmL N ℓ ≤ N := by unfold lmL; omega
  have he2 : e2L N ℓ ≤ N := by unfold e2L; omega
  have h2lm : 2 ^ lmL N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hlm
  have h2e2 : 2 ^ e2L N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he2
  have h2B : 2 ^ N * 64 ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hNB
  have hNle : N + 1 ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hNB
  have hZle : Zmax ≤ B :=
    le_trans (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hZB
  have hNZ : N * Zmax ≤ B := le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hZB
  have h21 := Nat.one_le_two_pow (n := N)
  have h2le : 2 ^ N ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h2B
  exact ⟨by omega, by omega, hZle, hNZ, hqp'.trans hpB, hPp.trans hpB, hP0,
    h2lm.trans h2le, h2e2.trans h2le⟩

theorem x7h_dimsL (N ℓ : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    (0 + 0 ≤ 0) ∧ 0 + 0 ≤ N ∧ 0 + lmL N ℓ ≤ N ∧ 0 + 0 ≤ lmL N ℓ ∧ lmL N ℓ + e2L N ℓ ≤ N ∧
      (∀ j, (0 ≤ j ∧ j < 0 + 0 ∨ 0 ≤ j ∧ j < 0 + lmL N ℓ) →
        ¬ (0 ≤ j ∧ j < 0 + 0 ∨ lmL N ℓ ≤ j ∧ j < lmL N ℓ + e2L N ℓ)) ∧
      lmL N ℓ ≤ N ∧ e2L N ℓ ≤ N := by
  unfold lmL e2L
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun j h => by omega, by omega,
    by omega⟩

theorem x7h_KR (K : ℕ) (hK : 200 < K) :
    12 < K ∧ 13 < K ∧ 14 < K ∧ 16 < K ∧ 6 < K ∧ 3 < K ∧ 19 < K ∧ 8 < K ∧ 8 < K := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem x7h_KL (K : ℕ) (hK : 200 < K) :
    9 < K ∧ 10 < K ∧ 11 < K ∧ 15 < K ∧ 6 < K ∧ 3 < K ∧ 19 < K ∧ 7 < K ∧ 7 < K := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem x7h_c4 (B : ℕ) (hB : 64 ≤ B) (s : ℕ) (hs : s ≤ 256) : s ≤ 4 * B := by omega

theorem x7h_c1 (B : ℕ) (hB : 64 ≤ B) (s : ℕ) (hs : s ≤ 64) : s ≤ B := le_trans hs hB

set_option maxHeartbeats 40000000 in
theorem Sem_sideL (N ℓ p q α β cap Zmax B V : ℕ) (z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N) (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hα : α < p)
    (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hL : ∀ k < 18, σ 19 (100 + k) = ([((2 ^ lmL N ℓ : ℕ) : ℤ), 0, 0, 0, (lmL N ℓ : ℤ), α, 0,
      ((2 ^ lmL N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ : ℕ) : ℤ), 0, 0, (lmL N ℓ : ℤ), (e2L N ℓ : ℤ), β,
      ((2 ^ e2L N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ * 2 : ℕ) : ℤ), 0, cap] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf z j) (hZ : ∀ j, |zf z j| ≤ Zmax) (h7 : σ 7 0 = 0)
    (h10 : ∀ i, σ 10 i = 0) (h15 : ∀ i, σ 15 i = 0)
    (hNB : 2 ^ N * 64 * (N + 1) ≤ B) (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B)
    (hcapB : cap ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (sideS 100 7 7 9 10 11 15 6 3 1) σ (fun y =>
      (y 1 0 = if cap < scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) then 1 else σ 1 0) ∧
      (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) ≤ cap →
        (∀ i, y 15 i = recF N (EL N ℓ) (psL N ℓ p q α β z) i) ∧
        y 19 118 = (psL N ℓ p q α β z).length) ∧
      (∀ t i, t ≠ 1 → t ≠ 9 → t ≠ 10 → t ≠ 11 → t ≠ 15 → t ≠ 6 → t ≠ 19 → y t i = σ t i) ∧
      (∀ i, i ≠ 118 → y 19 i = σ 19 i) ∧ |y 19 118| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r))
      (sideCost K Wb N (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q)
        (BfL N ℓ p q α z) (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z)) cap) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  obtain ⟨hB64, hNB', hZle, hNZ, hqB, hPB, hP0, h2lmB, h2e2B⟩ :=
    x7h_numsL N ℓ p q Zmax B hN hℓ hq hqp hp hNB hZB hpB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := x7h_dimsL N ℓ hℓ
  have hαB : α ≤ B := (le_of_lt hα).trans hpB
  have hβB : β ≤ B := (le_of_lt hβ).trans hpB
  have hP2m1 := x7h_P2m1 (p / q) hP0
  have hlmB : lmL N ℓ ≤ B := d7.trans hNB'
  have he2B : e2L N ℓ ≤ B := d8.trans hNB'
  have aH1 : ∀ k, |hkey (zf z) 0 0 0 (lmL N ℓ) 0 (k % 2 ^ lmL N ℓ)| ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ 0 0 0 (lmL N ℓ) 0 _ N d3 hNZ
  have aH2 : ∀ k, |hkey (zf z) 0 0 (lmL N ℓ) (e2L N ℓ) 0 (k % 2 ^ e2L N ℓ)| ≤ (B : ℤ) :=
    fun k => x7h_hk (zf z) Zmax B hZ 0 0 (lmL N ℓ) (e2L N ℓ) 0 _ N ((Nat.zero_add _).le.trans d8) hNZ
  have aX1 : ∀ k, X1L N ℓ p α z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aX2 : ∀ k, X2L N ℓ p α β z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aBf : ∀ k, BfL N ℓ p q α z k ≤ B * B + B := fun k => x7h_bfbL _ _ q B rfl (aX1 k)
  have aAf : ∀ k, AfL N ℓ p q α β z k ≤ B * B + B := fun k => x7h_afbL _ (p / q) B _ rfl hP0 hPB
  have aBbf : ∀ k, BbfL N ℓ p q α β z k ≤ B * B + B := fun k =>
    x7h_afbL _ (p / q) B _ rfl hP0 hPB
  have hcV := x7h_cV (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) cap B V hB64 hBV h2lmB h2e2B
    (twOf_le p q) hcapB
  have hKs := x7h_KL K hK
  exact Sem_side (K := K) (Wb := Wb) (low := low) (n := N) (t1 := 0) (l1 := 0) (c1 := 0)
    (d1 := lmL N ℓ) (t2 := 0) (l2 := 0) (c2 := lmL N ℓ) (d2 := e2L N ℓ) (TC1 := 7) (TC2 := 7)
    (RF := 15) (SF := 6) (ZT := 3) (V := V) (Zmax := Zmax) (X1F := 9) (CF := 10) (GF := 11)
    (N1 := 2 ^ lmL N ℓ) (N2 := 2 ^ e2L N ℓ) (p := p) (q := q) (gw := 0) (gm := 1) (P := p / q)
    (P2m1 := p / q * 2 - 1) (tw := twOf p q) (cap := cap) (PF := 19) (pb := 100) (Zf := zf z)
    (tcf1 := fun _ => 0) (tcf2 := fun _ => 0) (X1f := X1L N ℓ p α z) (X2f := X2L N ℓ p α β z)
    (Bf := BfL N ℓ p q α z) (Af := AfL N ℓ p q α β z) (Bbf := BbfL N ℓ p q α β z) (E := EL N ℓ)
    (sα := α) (c01 := 0) (c02 := β) (σ := σ)
    (hdis1 := Or.inl d1) (hn11 := d2) (hn12 := d3)
    (hdis2 := Or.inl d4) (hn21 := d2) (hn22 := d5)
    (hdj := d6) (hE := fun k1 k2 j => rfl) (hn0 := hN) (htw := twOf_le p q) (hp := hp)
    (hfr := by decide) (hfr2 := by decide) (hfrK := hKs) (hZf := hZf) (hZ := hZ)
    (htc1 := fun k hk => ⟨by rw [Nat.div_eq_of_lt hk, h7]; rfl, Nat.one_pos⟩)
    (htc2 := fun k hk => ⟨by rw [Nat.div_eq_of_lt hk, h7]; rfl, Nat.one_pos⟩)
    (hC0 := h10) (hR0 := h15)
    (hX1 := fun k _ => x7h_x1 _ p _ hp rfl)
    (hBf := fun k _ => x7h_bfL _ q _ (p / q) _ (x7h_tz0e _) rfl)
    (hX2 := fun k _ => x7h_x2 _ p _ hp rfl)
    (hA := fun k _ => x7h_AL 0 _ 1 (p / q) _ q _ rfl (x7h_tz0e _) hP0 rfl)
    (hB := fun k _ => x7h_BL 0 _ 1 (p / q) _ _ q _ rfl (x7h_tz0e _) hP0 hP2m1 rfl)
    (hKV1 := fun k _ => x7h_kv1 B V p q _ (p / q) _ _ _ _ _ 0 hB64 hBV (aH1 k)
      (x7h_hkm _ α B (aH1 k) hαB) (x7h_absc α B hαB) (x7h_abs0 B) hpB hqB (x7h_tz0B _ B) hPB
      (aBf k) h2lmB (aX1 k))
    (hKV2 := fun k _ => x7h_kv2 B V p q _ 1 0 (p / q) _ _ _ _ _ _ _ _ _ _ hB64 hBV (aH2 k)
      (x7h_hkm _ α B (aH2 k) hαB) (x7h_absc α B hαB) (x7h_absc2 β B hβB) hpB hqB
      (x7h_tz0B _ B) le_rfl (Nat.zero_le B) (x7h_tz0 _ 1) hPB (x7h_P2 _ B hPB) (aAf k) (aBbf k)
      (aX2 k) h2lmB h2e2B (twOf_le p q))
    (hBN := fun k _ => x7h_bn _ _ _ p q 9 11 B V hB64 hBV (aAf k) (aBbf k) h2lmB hpB hqB
      (x7h_c1 B hB64 _ (by norm_num)) (x7h_c1 B hB64 _ (by norm_num)))
    (hcV := hcV) (hN2V := x7h_N2V _ _ B V hB64 hBV h2lmB h2e2B) (hVW := hVW)
    (hV := x7h_hV 0 (lmL N ℓ) 0 (e2L N ℓ) _ _ N cap 15 6 3 7 7 Zmax 9 10 11 (p / q) 0 0 0
      (lmL N ℓ) 19 100 1 B V hB64 hBV (x7h_c1 B hB64 _ (by norm_num)) h2lmB
      (x7h_c1 B hB64 _ (by norm_num)) h2e2B h2lmB h2e2B hNB' (Nat.mul_le_mul hcapB hNB')
      (x7h_c4 B hB64 _ (by norm_num)) hZle hNZ hPB (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) hlmB (Nat.zero_le B) (Nat.zero_le B) hlmB he2B)
    (hPFV := hPFV)
    (hP0 := hL 0 (by norm_num)) (hP1 := hL 1 (by norm_num))
    (hP2 := hL 2 (by norm_num)) (hP3 := hL 3 (by norm_num))
    (hP4 := hL 4 (by norm_num)) (hP5 := hL 5 (by norm_num))
    (hP6 := hL 6 (by norm_num)) (hP7 := hL 7 (by norm_num))
    (hP8 := hL 8 (by norm_num)) (hP9 := hL 9 (by norm_num))
    (hP10 := hL 10 (by norm_num)) (hP11 := hL 11 (by norm_num))
    (hP12 := hL 12 (by norm_num)) (hP13 := hL 13 (by norm_num))
    (hP14 := hL 14 (by norm_num))
    (hP15 := (hL 15 (by norm_num)).trans (congrArg Nat.cast (Nat.mul_comm _ _)))
    (hP16 := hL 16 (by norm_num)) (hP17 := hL 17 (by norm_num))
    (hG0 := hG0) (hG1 := hG1) (hG2 := hG2) (hG3 := hG3.trans hP2m1.symm) (hG4 := hG4)
    (hG5 := hG5) (hpb := by norm_num) (h11 := r11) (h12 := r12) (h13 := r13) (h44 := r44)
    (h99 := h99)

set_option maxHeartbeats 40000000 in
theorem Sem_sideR (N ℓ w p q α β cap Zmax B V : ℕ) (τ : ℤ) (z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (h6 : 6 ∣ N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) (hq : 0 < q) (hqp : q ∣ p)
    (hp : 0 < p) (hα : α < p) (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hL : ∀ k < 18, σ 19 (120 + k) = ([((2 ^ e3R N ℓ : ℕ) : ℤ), 0, ((N / 6 : ℕ) : ℤ),
      (crR N ℓ : ℤ), (e3R N ℓ : ℤ), -(α : ℤ), 0, ((N1R N ℓ w : ℕ) : ℤ), ((2 ^ e4R N ℓ : ℕ) : ℤ),
      ((N / 6 : ℕ) : ℤ), ((N / 6 : ℕ) : ℤ), (rmR N ℓ : ℤ), (e4R N ℓ : ℤ), (α : ℤ) * τ + β,
      ((N2R N ℓ w : ℕ) : ℤ), ((N2R N ℓ w * 2 : ℕ) : ℤ), (w : ℤ), cap] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf z j) (hZ : ∀ j, |zf z j| ≤ Zmax) (hτ : |τ| ≤ Zmax)
    (h8 : ∀ i, σ 8 i = (tcodes (N / 6) w).getD i 0)
    (h13 : ∀ i, σ 13 i = 0) (h16 : ∀ i, σ 16 i = 0)
    (hNB : 4 ^ N * 64 * (N + 1) ≤ B) (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B)
    (hcapB : cap ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (sideS 120 8 8 12 13 14 16 6 3 1) σ (fun y =>
      (y 1 0 = if cap < scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) then 1 else σ 1 0) ∧
      (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) ≤ cap →
        (∀ i, y 16 i = recF N (ER N ℓ w) (psR N ℓ w p q α β τ z) i) ∧
        y 19 138 = (psR N ℓ w p q α β τ z).length) ∧
      (∀ t i, t ≠ 1 → t ≠ 12 → t ≠ 13 → t ≠ 14 → t ≠ 16 → t ≠ 6 → t ≠ 19 → y t i = σ t i) ∧
      (∀ i, i ≠ 138 → y 19 i = σ 19 i) ∧ |y 19 138| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r))
      (sideCost K Wb N (N1R N ℓ w) (N2R N ℓ w) (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q)
        (BfR N ℓ w p q α z) (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z)) cap) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  obtain ⟨hB64, hNB', hZle, hNZ, hqB, hPB, hP0, hwB, hN1B, hN2B, h3B, h2e3B, h2e4B⟩ :=
    x7h_numsR N ℓ w p q Zmax B hN hℓ hw hq hqp hp hNB hZB hpB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := x7h_dimsR N ℓ hℓ
  have hαB : α ≤ B := (le_of_lt hα).trans hpB
  have hβB : β ≤ B := (le_of_lt hβ).trans hpB
  have hτB : |τ| ≤ (B : ℤ) := le_trans hτ (Nat.cast_le.mpr hZle)
  have hP2m1 := x7h_P2m1 (p / q) hP0
  have h6B : N / 6 ≤ B := d12.trans hNB'
  have aT1 : ∀ k, tnz (N / 6) (tc1R N ℓ w k) ≤ w := fun k => m7_tnz_getD _ _ _
  have aT2 : ∀ k, tnz (N / 6) (tc2R N ℓ w k) ≤ w := fun k => m7_tnz_getD _ _ _
  have aH1 : ∀ k, |hkey (zf z) 0 (N / 6) (crR N ℓ) (e3R N ℓ) (tc1R N ℓ w k) (k % 2 ^ e3R N ℓ)|
      ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ 0 (N / 6) (crR N ℓ) (e3R N ℓ) _ _ N
      d13 hNZ
  have aH2 : ∀ k, |hkey (zf z) (N / 6) (N / 6) (rmR N ℓ) (e4R N ℓ) (tc2R N ℓ w k)
      (k % 2 ^ e4R N ℓ)| ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ (N / 6) (N / 6) (rmR N ℓ) (e4R N ℓ) _ _ N
      d14 hNZ
  have aX1 : ∀ k, X1R N ℓ w p α z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aX2 : ∀ k, X2R N ℓ w p α β τ z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aBf : ∀ k, BfR N ℓ w p q α z k ≤ B * B + B := fun k =>
    x7h_bfb _ _ q _ (p / q) B rfl (aX1 k) ((aT1 k).trans hwB) hPB
  have aAf : ∀ k, AfR N ℓ w p q α β τ z k ≤ B * B + B := fun k =>
    x7h_afb _ w _ (p / q) B _ rfl (aT2 k) hwB hP0 hPB
  have aBbf : ∀ k, BbfR N ℓ w p q α β τ z k ≤ B * B + B := fun k =>
    x7h_afb _ w _ (p / q) B _ rfl (aT2 k) hwB hP0 hPB
  have hcV := x7h_cV (N1R N ℓ w) (N2R N ℓ w) (twOf p q) cap B V hB64 hBV hN1B hN2B
    (twOf_le p q) hcapB
  exact Sem_side (K := K) (Wb := Wb) (low := low) (n := N) (t1 := 0) (l1 := N / 6)
    (c1 := crR N ℓ) (d1 := e3R N ℓ) (t2 := N / 6) (l2 := N / 6) (c2 := rmR N ℓ) (d2 := e4R N ℓ)
    (TC1 := 8) (TC2 := 8) (RF := 16) (SF := 6) (ZT := 3) (V := V) (Zmax := Zmax) (X1F := 12)
    (CF := 13) (GF := 14) (N1 := N1R N ℓ w) (N2 := N2R N ℓ w) (p := p) (q := q) (gw := w)
    (gm := 1) (P := p / q) (P2m1 := p / q * 2 - 1) (tw := twOf p q) (cap := cap) (PF := 19)
    (pb := 120) (Zf := zf z) (tcf1 := tc1R N ℓ w) (tcf2 := tc2R N ℓ w)
    (X1f := X1R N ℓ w p α z) (X2f := X2R N ℓ w p α β τ z) (Bf := BfR N ℓ w p q α z)
    (Af := AfR N ℓ w p q α β τ z) (Bbf := BbfR N ℓ w p q α β τ z) (E := ER N ℓ w)
    (sα := -(α : ℤ)) (c01 := 0) (c02 := (α : ℤ) * τ + β) (σ := σ)
    (hdis1 := Or.inl d1) (hn11 := d2) (hn12 := d3)
    (hdis2 := Or.inl d4) (hn21 := d5) (hn22 := d6)
    (hdj := d7) (hE := fun k1 k2 j => rfl) (hn0 := hN) (htw := twOf_le p q) (hp := hp)
    (hfr := by decide) (hfr2 := by decide) (hfrK := x7h_KR K hK) (hZf := hZf) (hZ := hZ)
    (htc1 := fun k hk => by
      have := helem_codes (tl := N / 6) (bl := e3R N ℓ) (w := w) (k := k) hk
      exact ⟨by rw [h8]; rfl, (mem_tcodes.mp this.1).1⟩)
    (htc2 := fun k hk => by
      have := helem_codes (tl := N / 6) (bl := e4R N ℓ) (w := w) (k := k) hk
      exact ⟨by rw [h8]; rfl, (mem_tcodes.mp this.1).1⟩)
    (hC0 := h13) (hR0 := h16)
    (hX1 := fun k _ => x7h_x1 _ p _ hp rfl)
    (hBf := fun k _ => x7h_bf _ q _ (p / q) _ rfl)
    (hX2 := fun k _ => x7h_x2 _ p _ hp rfl)
    (hA := fun k _ => x7h_A w _ 1 (p / q) _ q _ rfl (aT2 k) hP0 rfl)
    (hB := fun k _ => x7h_B w _ 1 (p / q) _ _ q _ rfl (aT2 k) hP0 hP2m1 rfl)
    (hKV1 := fun k _ => x7h_kv1 B V p q _ (p / q) _ _ _ _ _ 0 hB64 hBV (aH1 k)
      (x7h_hkmn _ α B (aH1 k) hαB) (x7h_absn α B hαB) (x7h_abs0 B) hpB hqB
      ((aT1 k).trans hwB) hPB (aBf k) hN1B (aX1 k))
    (hKV2 := fun k _ => x7h_kv2 B V p q _ 1 w (p / q) _ _ _ _ _ _ _ _ _ _ hB64 hBV (aH2 k)
      (x7h_hkmn _ α B (aH2 k) hαB) (x7h_absn α B hαB) (x7h_ατ α β B τ hαB hβB hτB) hpB hqB
      ((aT2 k).trans hwB) le_rfl hwB ((Nat.mul_one _).le.trans (aT2 k)) hPB (x7h_P2 _ B hPB)
      (aAf k) (aBbf k) (aX2 k) hN1B hN2B (twOf_le p q))
    (hBN := fun k _ => x7h_bn _ _ _ p q 12 14 B V hB64 hBV (aAf k) (aBbf k) hN1B hpB hqB
      (x7h_c1 B hB64 _ (by norm_num)) (x7h_c1 B hB64 _ (by norm_num)))
    (hcV := hcV) (hN2V := x7h_N2V _ _ B V hB64 hBV hN1B hN2B) (hVW := hVW)
    (hV := x7h_hV (N / 6) (e3R N ℓ) (N / 6) (e4R N ℓ) _ _ N cap 16 6 3 8 8 Zmax 12 13 14
      (p / q) 0 (crR N ℓ) (N / 6) (rmR N ℓ) 19 120 1 B V hB64 hBV h3B h2e3B h3B h2e4B hN1B hN2B
      hNB' (Nat.mul_le_mul hcapB hNB') (x7h_c4 B hB64 _ (by norm_num)) hZle hNZ hPB
      (Nat.zero_le B) h6B (d8.trans hNB') (d9.trans hNB') h6B h6B (d10.trans hNB')
      (d11.trans hNB'))
    (hPFV := hPFV)
    (hP0 := hL 0 (by norm_num)) (hP1 := hL 1 (by norm_num))
    (hP2 := hL 2 (by norm_num)) (hP3 := hL 3 (by norm_num))
    (hP4 := hL 4 (by norm_num)) (hP5 := hL 5 (by norm_num))
    (hP6 := hL 6 (by norm_num)) (hP7 := hL 7 (by norm_num))
    (hP8 := hL 8 (by norm_num)) (hP9 := hL 9 (by norm_num))
    (hP10 := hL 10 (by norm_num)) (hP11 := hL 11 (by norm_num))
    (hP12 := hL 12 (by norm_num)) (hP13 := hL 13 (by norm_num))
    (hP14 := hL 14 (by norm_num))
    (hP15 := (hL 15 (by norm_num)).trans (congrArg Nat.cast (Nat.mul_comm _ _)))
    (hP16 := hL 16 (by norm_num)) (hP17 := hL 17 (by norm_num))
    (hG0 := hG0) (hG1 := hG1) (hG2 := hG2) (hG3 := hG3.trans hP2m1.symm) (hG4 := hG4)
    (hG5 := hG5) (hpb := by norm_num) (h11 := r11) (h12 := r12) (h13 := r13) (h44 := r44)
    (h99 := h99)

end SIDEL

end VM
end SubsetSumPartialMatch.SubsetSum


