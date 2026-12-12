-- Prove2me | solution 1 for WelshChromaticSharp.k3_even_regime3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:08:46.064026+00:00
-- url     : https://prove2.me/submissions/d973ba28-1849-416f-9dd5-5c2fec9ec3a9

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_31.hex_5c.Thm_WelshChromaticSharp_k3_lt_of_mul_lt_mul_left
import Theorems.hex_ba.hex_8d.Thm_WelshChromaticSharp_k3_nat_add_sq
import Theorems.hex_7e.hex_e8.Thm_WelshChromaticSharp_k3_pow_le_pow_left
import Theorems.hex_f4.hex_26.Thm_WelshChromaticSharp_nat_binom_lb

open WelshChromaticSharp

theorem solution (k a b : Nat) (hk : 2 ≤ k) (hb : 0 < b) (ha2b : 2 * b ≤ a) :
    K3mRedMinus (2 * k) a b * K3mRedPlus (2 * k) a b < K3mRed0 (2 * k) a b ^ 2 := by
  let m : Nat := 2 * k
  let y : Nat := a - b
  have hy_ge : b ≤ y := by omega
  let A0 : Nat := b ^ 2 * (y + 2 * b) ^ (m - 1)
  let Am : Nat := b ^ 2 * (y + b) ^ (m - 1)
  let Ap : Nat := b ^ 2 * (y + 3 * b) ^ (m - 1)
  let B0 : Nat := 3 * b * (y + b) ^ m
  let Bm : Nat := 3 * b * y ^ m
  let Bp : Nat := 3 * b * (y + 2 * b) ^ m
  let C0 : Nat := (y + b) * y ^ m
  let Cm : Nat := y * (y - b) ^ m
  let Cp : Nat := (y + 2 * b) * (y + b) ^ m
  have h2i : ((2 : Nat) : Int) = 2 := rfl
  have h3i : ((3 : Nat) : Int) = 3 := rfl
  have hMinus_eq : K3mRedMinus m a b = ((Am + Bm + Cm : Nat) : Int) := by
    unfold K3mRedMinus
    have h1 : (a : Int) = (y : Int) + (b : Int) := by omega
    have h2 : (a : Int) - (b : Int) = (y : Int) := by omega
    have h3 : (a : Int) - 2 * (b : Int) = ((y - b : Nat) : Int) := by omega
    rw [h2, h3, h1]
    simp only [Am, Bm, Cm, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h3i]
  have hPlus_eq : K3mRedPlus m a b = ((Ap + Bp + Cp : Nat) : Int) := by
    unfold K3mRedPlus
    have h1 : (a : Int) + 2 * (b : Int) = (y : Int) + 3 * (b : Int) := by omega
    have h2 : (a : Int) + (b : Int) = (y : Int) + 2 * (b : Int) := by omega
    have h3 : (a : Int) = (y : Int) + (b : Int) := by omega
    rw [h1, h2, h3]
    simp only [Ap, Bp, Cp, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h2i, h3i]
  have h0_eq : K3mRed0 m a b = ((A0 + B0 + C0 : Nat) : Int) := by
    unfold K3mRed0
    have h1 : (a : Int) + (b : Int) = (y : Int) + 2 * (b : Int) := by omega
    have h2 : (a : Int) - (b : Int) = (y : Int) := by omega
    have h3 : (a : Int) = (y : Int) + (b : Int) := by omega
    rw [h1, h2, h3]
    simp only [A0, B0, C0, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h2i, h3i]
  have hdA : Am * Ap ≤ A0 ^ 2 := by
    have h1 : (y + b) * (y + 3 * b) ≤ (y + 2 * b) ^ 2 := by
      have hL : (y + b) * (y + 3 * b) = y * y + 4 * (y * b) + 3 * (b * b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : y * (3 * b) = 3 * (y * b) := by ac_rfl
        have t2 : b * y = y * b := Nat.mul_comm b y
        have t3 : b * (3 * b) = 3 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      have hR : (y + 2 * b) ^ 2 = y * y + 4 * (y * b) + 4 * (b * b) := by
        rw [k3_nat_add_sq]
        have t1 : 2 * (y * (2 * b)) = 4 * (y * b) := by ac_rfl
        have t2 : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
        rw [t1, t2]
      rw [hL, hR]; omega
    have hpow := k3_pow_le_pow_left h1 (m - 1)
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 (m - 1)] at hpow
    have hb4 : b ^ 2 * b ^ 2 = b ^ 4 := (Nat.pow_add b 2 2).symm
    have hA0sq : A0 ^ 2 = b ^ 4 * (y + 2 * b) ^ ((m - 1) * 2) := by
      simp only [A0]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hA0sq]; simp only [Am, Ap]
    calc b ^ 2 * (y + b) ^ (m - 1) * (b ^ 2 * (y + 3 * b) ^ (m - 1))
        = (b ^ 2 * b ^ 2) * ((y + b) ^ (m - 1) * (y + 3 * b) ^ (m - 1)) := by ac_rfl
      _ = b ^ 4 * ((y + b) ^ (m - 1) * (y + 3 * b) ^ (m - 1)) := by rw [hb4]
      _ ≤ b ^ 4 * (y + 2 * b) ^ ((m - 1) * 2) := Nat.mul_le_mul_left _ hpow
  have hdC : Cm * Cp ≤ C0 ^ 2 := by
    have h1 : y * (y + 2 * b) ≤ (y + b) ^ 2 := by
      rw [k3_nat_add_sq, Nat.mul_add]
      have t1 : y * (2 * b) = 2 * (y * b) := by ac_rfl
      rw [t1]; omega
    have h2 : (y - b) * (y + b) ≤ y ^ 2 := by
      have hy : y = (y - b) + b := by omega
      have hL : (y - b) * (y + b) = (y - b) * (y - b) + 2 * ((y - b) * b) := by
        have hyb : y + b = (y - b) + 2 * b := by omega
        rw [hyb, Nat.mul_add]
        have : (y - b) * (2 * b) = 2 * ((y - b) * b) := by ac_rfl
        rw [this]
      have hR : y ^ 2 = (y - b) * (y - b) + 2 * ((y - b) * b) + b * b := by
        conv => lhs; rw [hy]
        exact k3_nat_add_sq (y - b) b
      rw [hL, hR]; omega
    have hpow := k3_pow_le_pow_left h2 m
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 m] at hpow
    have hC0sq : C0 ^ 2 = (y + b) ^ 2 * y ^ (m * 2) := by
      simp only [C0]; rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [hC0sq]; simp only [Cm, Cp]
    calc y * (y - b) ^ m * ((y + 2 * b) * (y + b) ^ m)
        = (y * (y + 2 * b)) * ((y - b) ^ m * (y + b) ^ m) := by ac_rfl
      _ ≤ (y + b) ^ 2 * y ^ (m * 2) := Nat.mul_le_mul h1 hpow
  have hcAB : Am * Bp + Bm * Ap ≤ 2 * A0 * B0 := by
    have h_rel : y * (y + 3 * b) ≤ (y + b) * (y + 2 * b) := by
      have hL : y * (y + 3 * b) = y * y + 3 * (y * b) := by
        rw [Nat.mul_add]; have : y * (3 * b) = 3 * (y * b) := (by ac_rfl); rw [this]
      have hR : (y + b) * (y + 2 * b) = y * y + 3 * (y * b) + 2 * (b * b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : y * (2 * b) = 2 * (y * b) := by ac_rfl
        have t2 : b * y = y * b := Nat.mul_comm b y
        have t3 : b * (2 * b) = 2 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hL, hR]; omega
    have hpow := k3_pow_le_pow_left h_rel (m - 1)
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left (3 * b ^ 3 * y) hpow
    have hm1 : m = (m - 1) + 1 := by omega
    have hb3 : b ^ 2 * b = b ^ 3 := (Nat.pow_succ b 2).symm
    have hBmAp : Bm * Ap = 3 * b ^ 3 * y * (y ^ (m - 1) * (y + 3 * b) ^ (m - 1)) := by
      have hym : y ^ m = y ^ (m - 1) * y := by conv => lhs; rw [hm1, Nat.pow_succ]
      simp only [Bm, Ap]; rw [hym]
      calc _ = 3 * (b ^ 2 * b) * y * (y ^ (m - 1) * (y + 3 * b) ^ (m - 1)) := by ac_rfl
        _ = _ := by rw [hb3]
    have h2A0B0 : 2 * A0 * B0 = Am * Bp + 3 * b ^ 3 * y * ((y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1)) := by
      have hyb : (y + b) ^ m = (y + b) ^ (m - 1) * (y + b) := by conv => lhs; rw [hm1, Nat.pow_succ]
      have hy2b : (y + 2 * b) ^ m = (y + 2 * b) ^ (m - 1) * (y + 2 * b) := by conv => lhs; rw [hm1, Nat.pow_succ]
      simp only [A0, B0, Am, Bp]; rw [hyb, hy2b]
      have hL : 2 * (b ^ 2 * (y + 2 * b) ^ (m - 1)) * (3 * b * ((y + b) ^ (m - 1) * (y + b))) =
          3 * b ^ 3 * (y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1) * (2 * (y + b)) := by
        calc _ = 3 * (b ^ 2 * b) * (y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1) * (2 * (y + b)) := by ac_rfl
          _ = _ := by rw [hb3]
      have hR1 : b ^ 2 * (y + b) ^ (m - 1) * (3 * b * ((y + 2 * b) ^ (m - 1) * (y + 2 * b))) =
          3 * b ^ 3 * (y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1) * (y + 2 * b) := by
        calc _ = 3 * (b ^ 2 * b) * (y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1) * (y + 2 * b) := by ac_rfl
          _ = _ := by rw [hb3]
      rw [hL, hR1]
      have h2y : 2 * (y + b) = (y + 2 * b) + y := by omega
      rw [h2y, Nat.mul_add]
      have ht : 3 * b ^ 3 * (y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1) * y =
          3 * b ^ 3 * y * ((y + b) ^ (m - 1) * (y + 2 * b) ^ (m - 1)) := by ac_rfl
      rw [ht]
    rw [h2A0B0, hBmAp]; exact Nat.add_le_add_left hmul _
  have hcBC : Bm * Cp + Cm * Bp ≤ 2 * B0 * C0 := by
    have h_rel : (y - b) * (y + 2 * b) ≤ y * (y + b) := by
      have hy : y = (y - b) + b := by omega
      have hL : (y - b) * (y + 2 * b) = (y - b) * (y - b) + 3 * ((y - b) * b) := by
        have h1 : y + 2 * b = (y - b) + 3 * b := by omega
        rw [h1, Nat.mul_add]
        have : (y - b) * (3 * b) = 3 * ((y - b) * b) := by ac_rfl
        rw [this]
      have hR : y * (y + b) = (y - b) * (y - b) + 3 * ((y - b) * b) + 2 * (b * b) := by
        have h1 : y + b = (y - b) + 2 * b := by omega
        have hprod : y * (y + b) = ((y - b) + b) * ((y - b) + 2 * b) := by rw [← hy, ← h1]
        rw [hprod]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : (y - b) * (2 * b) = 2 * ((y - b) * b) := by ac_rfl
        have t2 : b * (y - b) = (y - b) * b := Nat.mul_comm _ _
        have t3 : b * (2 * b) = 2 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hL, hR]; omega
    have hpow := k3_pow_le_pow_left h_rel m
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left (3 * b * y) hpow
    have hCmBp : Cm * Bp = 3 * b * y * ((y - b) ^ m * (y + 2 * b) ^ m) := by simp only [Cm, Bp]; ac_rfl
    have h2B0C0 : 2 * B0 * C0 = Bm * Cp + 3 * b * y * (y ^ m * (y + b) ^ m) := by
      simp only [B0, C0, Bm, Cp]
      have h2y : 2 * (y + b) = (y + 2 * b) + y := by omega
      calc 2 * (3 * b * (y + b) ^ m) * ((y + b) * y ^ m)
          = 3 * b * y ^ m * (y + b) ^ m * (2 * (y + b)) := by ac_rfl
        _ = 3 * b * y ^ m * (y + b) ^ m * ((y + 2 * b) + y) := by rw [h2y]
        _ = 3 * b * y ^ m * (y + b) ^ m * (y + 2 * b) + 3 * b * y ^ m * (y + b) ^ m * y := Nat.mul_add _ _ _
        _ = 3 * b * y ^ m * ((y + 2 * b) * (y + b) ^ m) + 3 * b * y * (y ^ m * (y + b) ^ m) := by
              have t1 : 3 * b * y ^ m * (y + b) ^ m * (y + 2 * b) = 3 * b * y ^ m * ((y + 2 * b) * (y + b) ^ m) := by ac_rfl
              have t2 : 3 * b * y ^ m * (y + b) ^ m * y = 3 * b * y * (y ^ m * (y + b) ^ m) := by ac_rfl
              rw [t1, t2]
    rw [h2B0C0, hCmBp]; exact Nat.add_le_add_left hmul _
  have hdBcAC : Bm * Bp + Am * Cp + Ap * Cm < B0 ^ 2 + 2 * A0 * C0 := by
    let S : Nat := (y + b) ^ 2
    let T : Nat := y * (y + 2 * b)
    let U : Nat := (y - b) * (y + 3 * b)
    have hST : S = T + b ^ 2 := by
      simp only [S, T]
      rw [k3_nat_add_sq, Nat.mul_add, Nat.pow_two]
      have t1 : y * (2 * b) = 2 * (y * b) := by ac_rfl
      rw [t1]
    have hUT : U ≤ T := by
      simp only [U, T]
      have hy : y = (y - b) + b := by omega
      have hL : (y - b) * (y + 3 * b) = (y - b) * (y - b) + 4 * ((y - b) * b) := by
        have h1 : y + 3 * b = (y - b) + 4 * b := by omega
        rw [h1, Nat.mul_add]; have : (y - b) * (4 * b) = 4 * ((y - b) * b) := (by ac_rfl); rw [this]
      have hR : y * (y + 2 * b) = (y - b) * (y - b) + 4 * ((y - b) * b) + 3 * (b * b) := by
        have h1 : y + 2 * b = (y - b) + 3 * b := by omega
        have hprod : y * (y + 2 * b) = ((y - b) + b) * ((y - b) + 3 * b) := by rw [← hy, ← h1]
        rw [hprod]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : (y - b) * (3 * b) = 3 * ((y - b) * b) := by ac_rfl
        have t2 : b * (y - b) = (y - b) * b := Nat.mul_comm _ _
        have t3 : b * (3 * b) = 3 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hL, hR]; omega
    have hUmTm : U ^ m ≤ T ^ m := k3_pow_le_pow_left hUT m
    let W : Nat := (y + b) * (y + 2 * b) * (y + 3 * b)
    have hW_B0sq : W * B0 ^ 2 = 9 * b ^ 2 * W * S ^ m := by
      simp only [B0, S]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 m]
      have : 3 ^ 2 = 9 := rfl; rw [this]; ac_rfl
    have hW_BmBp : W * (Bm * Bp) = 9 * b ^ 2 * W * T ^ m := by
      simp only [Bm, Bp, T]; rw [Nat.mul_pow]
      have hb2 : b * b = b ^ 2 := (Nat.pow_two b).symm
      calc W * (3 * b * y ^ m * (3 * b * (y + 2 * b) ^ m))
          = (3 * 3) * (b * b) * W * (y ^ m * (y + 2 * b) ^ m) := by ac_rfl
        _ = 9 * (b * b) * W * (y ^ m * (y + 2 * b) ^ m) := rfl
        _ = 9 * b ^ 2 * W * (y ^ m * (y + 2 * b) ^ m) := by rw [hb2]
    have hW_AmCp : W * (Am * Cp) = b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m := by
      have hm1 : (y + b) * (y + b) ^ (m - 1) = (y + b) ^ m := by
        have h : m = (m - 1) + 1 := by omega
        conv => rhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hSm : (y + b) ^ m * (y + b) ^ m = S ^ m := by
        simp only [S]; rw [Nat.pow_two, Nat.mul_pow]
      have hy2sq : (y + 2 * b) * (y + 2 * b) = (y + 2 * b) ^ 2 := (Nat.pow_two _).symm
      simp only [W, Am, Cp]
      calc (y + b) * (y + 2 * b) * (y + 3 * b) * (b ^ 2 * (y + b) ^ (m - 1) * ((y + 2 * b) * (y + b) ^ m))
          = b ^ 2 * (((y + 2 * b) * (y + 2 * b)) * (y + 3 * b)) *
            (((y + b) * (y + b) ^ (m - 1)) * (y + b) ^ m) := by ac_rfl
        _ = b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m := by rw [hy2sq, hm1, hSm]
    have hW_2A0C0 : W * (2 * A0 * C0) = 2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m := by
      have hm1 : (y + 2 * b) * (y + 2 * b) ^ (m - 1) = (y + 2 * b) ^ m := by
        have h : m = (m - 1) + 1 := by omega
        conv => rhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hTm : y ^ m * (y + 2 * b) ^ m = T ^ m := by simp only [T]; rw [Nat.mul_pow]
      have hybsq : (y + b) * (y + b) = (y + b) ^ 2 := (Nat.pow_two _).symm
      simp only [W, A0, C0]
      calc (y + b) * (y + 2 * b) * (y + 3 * b) * (2 * (b ^ 2 * (y + 2 * b) ^ (m - 1)) * ((y + b) * y ^ m))
          = 2 * b ^ 2 * (((y + b) * (y + b)) * (y + 3 * b)) *
            (y ^ m * ((y + 2 * b) * (y + 2 * b) ^ (m - 1))) := by ac_rfl
        _ = 2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m := by rw [hybsq, hm1, hTm]
    have hW_ApCm : W * (Ap * Cm) = b ^ 2 * (y * (y + b) * (y + 2 * b)) * U ^ m := by
      have hm1 : (y + 3 * b) * (y + 3 * b) ^ (m - 1) = (y + 3 * b) ^ m := by
        have h : m = (m - 1) + 1 := by omega
        conv => rhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hUm : (y - b) ^ m * (y + 3 * b) ^ m = U ^ m := by simp only [U]; rw [Nat.mul_pow]
      simp only [W, Ap, Cm]
      calc (y + b) * (y + 2 * b) * (y + 3 * b) * (b ^ 2 * (y + 3 * b) ^ (m - 1) * (y * (y - b) ^ m))
          = b ^ 2 * (y * (y + b) * (y + 2 * b)) *
            ((y - b) ^ m * ((y + 3 * b) * (y + 3 * b) ^ (m - 1))) := by ac_rfl
        _ = b ^ 2 * (y * (y + b) * (y + 2 * b)) * U ^ m := by rw [hm1, hUm]
    have hBin : T ^ m + m * b ^ 2 * T ^ (m - 1) ≤ S ^ m := by
      rw [hST]; exact nat_binom_lb T (b ^ 2) m
    have hBinT : T * T ^ m + m * b ^ 2 * T ^ m ≤ T * S ^ m := by
      have hm1 : T * T ^ (m - 1) = T ^ m := by
        have h : m = (m - 1) + 1 := by omega
        conv => rhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hmul := Nat.mul_le_mul_left T hBin
      rw [Nat.mul_add] at hmul
      have hmid : T * (m * b ^ 2 * T ^ (m - 1)) = m * b ^ 2 * T ^ m := by
        calc _ = m * b ^ 2 * (T * T ^ (m - 1)) := by ac_rfl
          _ = m * b ^ 2 * T ^ m := by rw [hm1]
      rw [hmid] at hmul; exact hmul
    let CS : Nat := (y + 2 * b) * (y + 3 * b) * (8 * y + 7 * b)
    have h9W : 9 * W = CS + (y + 2 * b) ^ 2 * (y + 3 * b) := by
      have hlin : 9 * (y + b) = (8 * y + 7 * b) + (y + 2 * b) := by omega
      simp only [W, CS]
      calc 9 * ((y + b) * (y + 2 * b) * (y + 3 * b))
          = (9 * (y + b)) * ((y + 2 * b) * (y + 3 * b)) := by ac_rfl
        _ = ((8 * y + 7 * b) + (y + 2 * b)) * ((y + 2 * b) * (y + 3 * b)) := by rw [hlin]
        _ = (8 * y + 7 * b) * ((y + 2 * b) * (y + 3 * b)) + (y + 2 * b) * ((y + 2 * b) * (y + 3 * b)) := Nat.add_mul _ _ _
        _ = (y + 2 * b) * (y + 3 * b) * (8 * y + 7 * b) + (y + 2 * b) ^ 2 * (y + 3 * b) := by
              have t1 : (8 * y + 7 * b) * ((y + 2 * b) * (y + 3 * b)) = (y + 2 * b) * (y + 3 * b) * (8 * y + 7 * b) := by ac_rfl
              have t2 : (y + 2 * b) * ((y + 2 * b) * (y + 3 * b)) = (y + 2 * b) ^ 2 * (y + 3 * b) := by
                rw [Nat.pow_two]; ac_rfl
              rw [t1, t2]
    have hCT : 9 * W + y * (y + b) * (y + 2 * b) =
        2 * ((y + b) ^ 2 * (y + 3 * b)) + CS + b ^ 2 * (4 * y + 6 * b) := by
      -- Since 9*W = CS + (y+2b)^2*(y+3b), this reduces to:
      -- (y+2b)^2*(y+3b) + y*(y+b)*(y+2b) = 2*(y+b)^2*(y+3b) + b^2*(4y+6b)!
      have hdiff : (y + 2 * b) ^ 2 * (y + 3 * b) + y * (y + b) * (y + 2 * b) =
          2 * ((y + b) ^ 2 * (y + 3 * b)) + b ^ 2 * (4 * y + 6 * b) := by
        -- Expand both sides explicitly in y^3, y^2*b, y*b^2, b^3
        have hA : (y + 2 * b) ^ 2 * (y + 3 * b) =
            y * y * y + 7 * (y * y * b) + 16 * (y * b * b) + 12 * (b * b * b) := by
          have h1 : (y + 2 * b) ^ 2 = y * y + 4 * (y * b) + 4 * (b * b) := by
            rw [k3_nat_add_sq]
            have t1 : 2 * (y * (2 * b)) = 4 * (y * b) := by ac_rfl
            have t2 : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
            rw [t1, t2]
          rw [h1]; simp only [Nat.add_mul, Nat.mul_add]
          have r1 : y * y * (3 * b) = 3 * (y * y * b) := by ac_rfl
          have r2 : 4 * (y * b) * y = 4 * (y * y * b) := by ac_rfl
          have r3 : 4 * (y * b) * (3 * b) = 12 * (y * b * b) := by ac_rfl
          have r4 : 4 * (b * b) * y = 4 * (y * b * b) := by ac_rfl
          have r5 : 4 * (b * b) * (3 * b) = 12 * (b * b * b) := by ac_rfl
          rw [r1, r2, r3, r4, r5]; omega
        have hB : y * (y + b) * (y + 2 * b) =
            y * y * y + 3 * (y * y * b) + 2 * (y * b * b) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have r1 : y * y * (2 * b) = 2 * (y * y * b) := by ac_rfl
          have r2 : y * b * y = y * y * b := by ac_rfl
          have r3 : y * b * (2 * b) = 2 * (y * b * b) := by ac_rfl
          rw [r1, r2, r3]; omega
        have hC : 2 * ((y + b) ^ 2 * (y + 3 * b)) =
            2 * (y * y * y) + 10 * (y * y * b) + 14 * (y * b * b) + 6 * (b * b * b) := by
          rw [k3_nat_add_sq]; simp only [Nat.add_mul, Nat.mul_add]
          have r1 : y * y * (3 * b) = 3 * (y * y * b) := by ac_rfl
          have r2 : 2 * (y * b) * y = 2 * (y * y * b) := by ac_rfl
          have r3 : 2 * (y * b) * (3 * b) = 6 * (y * b * b) := by ac_rfl
          have r4 : b * b * y = y * b * b := by ac_rfl
          have r5 : b * b * (3 * b) = 3 * (b * b * b) := by ac_rfl
          rw [r1, r2, r3, r4, r5]; omega
        have hD : b ^ 2 * (4 * y + 6 * b) = 4 * (y * b * b) + 6 * (b * b * b) := by
          rw [Nat.pow_two, Nat.mul_add]
          have r1 : b * b * (4 * y) = 4 * (y * b * b) := by ac_rfl
          have r2 : b * b * (6 * b) = 6 * (b * b * b) := by ac_rfl
          rw [r1, r2]
        rw [hA, hB, hC, hD]; omega
      rw [h9W]; omega
    have hstrict_coeff : T * (b ^ 2 * (4 * y + 6 * b)) < CS * (m * b ^ 2) := by
      have hcore : y * (4 * y + 6 * b) < (y + 3 * b) * (8 * y + 7 * b) * m := by
        have h1 : y * (4 * y + 6 * b) < (y + 3 * b) * (8 * y + 7 * b) := by
          have hL : y * (4 * y + 6 * b) = 4 * (y * y) + 6 * (y * b) := by
            rw [Nat.mul_add]
            have t1 : y * (4 * y) = 4 * (y * y) := by ac_rfl
            have t2 : y * (6 * b) = 6 * (y * b) := by ac_rfl
            rw [t1, t2]
          have hR : (y + 3 * b) * (8 * y + 7 * b) = 8 * (y * y) + 31 * (y * b) + 21 * (b * b) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have t1 : y * (8 * y) = 8 * (y * y) := by ac_rfl
            have t2 : y * (7 * b) = 7 * (y * b) := by ac_rfl
            have t3 : 3 * b * (8 * y) = 24 * (y * b) := by ac_rfl
            have t4 : 3 * b * (7 * b) = 21 * (b * b) := by ac_rfl
            rw [t1, t2, t3, t4]; omega
          rw [hL, hR]
          have hy2 : 0 < y * y := Nat.mul_pos (by omega) (by omega)
          omega
        exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega))
      have hmul := Nat.mul_lt_mul_of_pos_left hcore (Nat.mul_pos (show 0 < y + 2 * b by omega) (Nat.pow_pos (n := 2) hb))
      calc T * (b ^ 2 * (4 * y + 6 * b))
          = (y + 2 * b) * b ^ 2 * (y * (4 * y + 6 * b)) := by simp only [T]; ac_rfl
        _ < (y + 2 * b) * b ^ 2 * ((y + 3 * b) * (8 * y + 7 * b) * m) := hmul
        _ = CS * (m * b ^ 2) := by simp only [CS]; ac_rfl
    have hTpos : 0 < T := Nat.mul_pos (by omega) (by omega)
    have hTm_pos : 0 < T ^ m := Nat.pow_pos hTpos
    have hTW : T * (W * (Bm * Bp + Am * Cp + Ap * Cm)) <
        T * (W * (B0 ^ 2 + 2 * A0 * C0)) := by
      rw [Nat.mul_add W, Nat.mul_add W, Nat.mul_add W, hW_BmBp, hW_AmCp, hW_ApCm, hW_B0sq, hW_2A0C0]
      have hU_step : b ^ 2 * (y * (y + b) * (y + 2 * b)) * U ^ m ≤
          b ^ 2 * (y * (y + b) * (y + 2 * b)) * T ^ m :=
        Nat.mul_le_mul_left _ hUmTm
      have hBinCS := Nat.mul_le_mul_left (b ^ 2 * CS) hBinT
      have hStr := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left hstrict_coeff (Nat.pow_pos (n := 2) hb)) hTm_pos
      have hL_ub : T * (9 * b ^ 2 * W * T ^ m + b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m +
          b ^ 2 * (y * (y + b) * (y + 2 * b)) * U ^ m) ≤
          T * (b ^ 2 * (9 * W + y * (y + b) * (y + 2 * b)) * T ^ m +
          b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m) := by
        have h1 : 9 * b ^ 2 * W * T ^ m + b ^ 2 * (y * (y + b) * (y + 2 * b)) * U ^ m ≤
            b ^ 2 * (9 * W + y * (y + b) * (y + 2 * b)) * T ^ m := by
          have : b ^ 2 * (9 * W + y * (y + b) * (y + 2 * b)) * T ^ m =
              9 * b ^ 2 * W * T ^ m + b ^ 2 * (y * (y + b) * (y + 2 * b)) * T ^ m := by
            rw [Nat.mul_add, Nat.add_mul]
            have : b ^ 2 * (9 * W) * T ^ m = 9 * b ^ 2 * W * T ^ m := by ac_rfl
            rw [this]
          rw [this]; exact Nat.add_le_add_left hU_step _
        apply Nat.mul_le_mul_left T
        omega
      have hR_eq : T * (9 * b ^ 2 * W * S ^ m + 2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m) =
          T * (b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m) +
          b ^ 2 * CS * (T * S ^ m) +
          T * (2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m) := by
        have h1 : 9 * b ^ 2 * W = b ^ 2 * CS + b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) := by
          have : 9 * b ^ 2 * W = b ^ 2 * (9 * W) := by ac_rfl
          rw [this, h9W, Nat.mul_add]
        rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : T * (b ^ 2 * CS * S ^ m) = b ^ 2 * CS * (T * S ^ m) := by ac_rfl
        rw [t1]; omega
      have hL_eq : T * (b ^ 2 * (9 * W + y * (y + b) * (y + 2 * b)) * T ^ m +
          b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m) =
          T * (b ^ 2 * ((y + 2 * b) ^ 2 * (y + 3 * b)) * S ^ m) +
          b ^ 2 * CS * (T * T ^ m) +
          T * (2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m) +
          b ^ 2 * (T * (b ^ 2 * (4 * y + 6 * b))) * T ^ m := by
        rw [hCT, Nat.mul_add (b ^ 2), Nat.mul_add (b ^ 2), Nat.add_mul, Nat.add_mul,
            Nat.mul_add T, Nat.mul_add T, Nat.mul_add T]
        have t1 : T * (b ^ 2 * (2 * ((y + b) ^ 2 * (y + 3 * b))) * T ^ m) =
            T * (2 * b ^ 2 * ((y + b) ^ 2 * (y + 3 * b)) * T ^ m) := by ac_rfl
        have t2 : T * (b ^ 2 * CS * T ^ m) = b ^ 2 * CS * (T * T ^ m) := by ac_rfl
        have t3 : T * (b ^ 2 * (b ^ 2 * (4 * y + 6 * b)) * T ^ m) =
            b ^ 2 * (T * (b ^ 2 * (4 * y + 6 * b))) * T ^ m := by ac_rfl
        rw [t1, t2, t3]; omega
      have hStr2 : b ^ 2 * (T * (b ^ 2 * (4 * y + 6 * b))) * T ^ m <
          b ^ 2 * CS * (m * b ^ 2 * T ^ m) := by
        have : b ^ 2 * (CS * (m * b ^ 2)) * T ^ m = b ^ 2 * CS * (m * b ^ 2 * T ^ m) := by ac_rfl
        rw [← this]; exact hStr
      rw [hR_eq]
      rw [hL_eq] at hL_ub
      rw [Nat.mul_add] at hBinCS
      omega
    exact k3_lt_of_mul_lt_mul_left (k3_lt_of_mul_lt_mul_left hTW)
  have hmain_nat : (Am + Bm + Cm) * (Ap + Bp + Cp) < (A0 + B0 + C0) ^ 2 := by
    have hL : (Am + Bm + Cm) * (Ap + Bp + Cp) =
        Am * Ap + Cm * Cp + (Am * Bp + Bm * Ap) + (Bm * Cp + Cm * Bp) +
        (Bm * Bp + Am * Cp + Ap * Cm) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hc : Cm * Ap = Ap * Cm := Nat.mul_comm Cm Ap
      rw [hc]; omega
    have hR : (A0 + B0 + C0) ^ 2 =
        A0 ^ 2 + C0 ^ 2 + 2 * A0 * B0 + 2 * B0 * C0 + (B0 ^ 2 + 2 * A0 * C0) := by
      rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add]
      have s1 : A0 * A0 = A0 ^ 2 := (Nat.pow_two A0).symm
      have s2 : B0 * B0 = B0 ^ 2 := (Nat.pow_two B0).symm
      have s3 : C0 * C0 = C0 ^ 2 := (Nat.pow_two C0).symm
      have s4 : B0 * A0 = A0 * B0 := Nat.mul_comm _ _
      have s5 : C0 * A0 = A0 * C0 := Nat.mul_comm _ _
      have s6 : C0 * B0 = B0 * C0 := Nat.mul_comm _ _
      have s7 : 2 * A0 * B0 = 2 * (A0 * B0) := Nat.mul_assoc _ _ _
      have s8 : 2 * B0 * C0 = 2 * (B0 * C0) := Nat.mul_assoc _ _ _
      have s9 : 2 * A0 * C0 = 2 * (A0 * C0) := Nat.mul_assoc _ _ _
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]; omega
    rw [hL, hR]; omega
  rw [hMinus_eq, hPlus_eq, h0_eq]
  have hm := Int.ofNat_lt.mpr hmain_nat
  simp only [Int.natCast_mul, Int.natCast_pow] at hm ⊢
  exact hm
