-- Prove2me | Definitions.hex_f1.hex_56.Def_ALMC_042
-- name    : ALMC_042
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:56:35.644895+00:00
-- url     : https://prove2.me/theorems/f156ca6f-baba-5fa9-b7a0-7a189cbee6b6
-- title:
--   Almost-linear modular composition library, part 042
-- statement:
--   Part `ALMC_042` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.OptimizedParameters`, `Solutions.AL.OptimizedParameterReal` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_024`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_b9.hex_1d.Def_ALMC_024

section
namespace AlmostLinear
def optimizedParameterCount (k : ℕ) : ℕ := Nat.sqrt ((k - 1) / 2) + 1
theorem optimizedParameterCount_pos (k : ℕ) : 0 < optimizedParameterCount k := by
  unfold optimizedParameterCount
  omega
@[simp] theorem optimizedParameterCount_zero : optimizedParameterCount 0 = 1 := by
  norm_num [optimizedParameterCount]
theorem optimizedParameterCount_le (k : ℕ) (hk : 0 < k) :
    optimizedParameterCount k ≤ k := by
  have hs := Nat.sqrt_le_self ((k - 1) / 2)
  have hd := Nat.div_le_self (k - 1) 2
  unfold optimizedParameterCount
  omega
theorem optimizedParameterCount_le_sqrt_half_add_one (k : ℕ) :
    optimizedParameterCount k ≤ Nat.sqrt (k / 2) + 1 := by
  unfold optimizedParameterCount
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.sub_le k 1))) 1
theorem optimizedParameterCount_square (k : ℕ) :
    k ≤ 2 * optimizedParameterCount k ^ 2 := by
  have hs := Nat.lt_succ_sqrt ((k - 1) / 2)
  have hd := Nat.mod_add_div (k - 1) 2
  have hm := Nat.mod_lt (k - 1) (by decide : 0 < 2)
  unfold optimizedParameterCount
  simp only [Nat.succ_eq_add_one] at hs
  have hk : k ≤ 2 * ((k - 1) / 2) + 2 := by omega
  nlinarith
theorem optimizedParameterCount_pred_square (k : ℕ) (hk : 0 < k) :
    2 * (optimizedParameterCount k - 1) ^ 2 < k := by
  have hs := Nat.sqrt_le' ((k - 1) / 2)
  have hd := Nat.div_mul_le_self (k - 1) 2
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  unfold optimizedParameterCount
  simp only [Nat.add_sub_cancel]
  nlinarith
theorem balancedExponentCeiling_le_of_le_mul (k m b : ℕ) (hm : 0 < m)
    (hk : k ≤ b * m) : balancedExponentCeiling k m ≤ b := by
  have hdiv := Nat.mod_add_div k m
  have hquot : k / m ≤ b := by
    have hprod := Nat.div_mul_le_self k m
    nlinarith
  unfold balancedExponentCeiling
  split_ifs with hrem
  · omega
  · have hpositive : 0 < k % m := Nat.pos_of_ne_zero hrem
    have hstrict : k / m < b := by nlinarith
    omega
theorem optimizedExponentCeiling_le (k : ℕ) :
    balancedExponentCeiling k (optimizedParameterCount k) ≤ 2 * optimizedParameterCount k := by
  apply balancedExponentCeiling_le_of_le_mul _ _ _ (optimizedParameterCount_pos k)
  simpa [pow_two, Nat.mul_assoc] using optimizedParameterCount_square k
def optimizedExponents (k : ℕ) : List ℕ := balancedExponents k (optimizedParameterCount k)
@[simp] theorem optimizedExponents_sum (k : ℕ) : (optimizedExponents k).sum = k :=
  balancedExponents_sum _ _
@[simp] theorem optimizedExponents_length (k : ℕ) :
    (optimizedExponents k).length = optimizedParameterCount k :=
  balancedExponents_length _ _ (optimizedParameterCount_pos k)
def optimizedPrecision (k : ℕ) : ℕ := digitPrecision (dyadicRadices (optimizedExponents k))
theorem dyadicDigitPrecision_le_capacity (es : List ℕ) :
    digitPrecision (dyadicRadices es) ≤ 2 ^ es.sum := by
  simp only [digitPrecision, digitDegree_dyadicRadices_eq_sum]
  induction es with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Nat.pow_add]
      have ha : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      have he := Nat.sub_add_cancel ha
      have hp := Nat.mul_le_mul_left (2 ^ e) ih
      have hD := Nat.mul_le_mul_right ((es.map (fun e => 2 ^ e - 1)).sum) ha
      nlinarith
theorem optimizedPrecision_le_capacity (k : ℕ) : optimizedPrecision k ≤ 2 ^ k := by
  change digitPrecision (dyadicRadices (optimizedExponents k)) ≤ 2 ^ k
  simpa only [optimizedExponents_sum] using dyadicDigitPrecision_le_capacity (optimizedExponents k)
theorem optimizedPrecision_pos (k : ℕ) : 0 < optimizedPrecision k := by
  unfold optimizedPrecision digitPrecision
  omega
theorem optimizedPrecision_le (k : ℕ) :
    optimizedPrecision k ≤ optimizedParameterCount k *
      2 ^ balancedExponentCeiling k (optimizedParameterCount k) :=
  balancedDigitPrecision_le _ _ (optimizedParameterCount_pos k)
theorem optimizedPrecision_mul_four_pow_le (k : ℕ) :
    optimizedPrecision k * 4 ^ optimizedParameterCount k ≤
      optimizedParameterCount k *
        2 ^ (2 * optimizedParameterCount k +
          balancedExponentCeiling k (optimizedParameterCount k)) := by
  have hfour : 4 ^ optimizedParameterCount k = 2 ^ (2 * optimizedParameterCount k) := by
    rw [Nat.pow_mul]
  calc
    _ ≤ (optimizedParameterCount k * 2 ^ balancedExponentCeiling k (optimizedParameterCount k)) *
        4 ^ optimizedParameterCount k := Nat.mul_le_mul_right _ (optimizedPrecision_le k)
    _ = _ := by rw [hfour, Nat.pow_add]; ring
theorem optimizedParameterExponent_le (k : ℕ) :
    2 * optimizedParameterCount k + balancedExponentCeiling k (optimizedParameterCount k) ≤
      4 * Nat.sqrt (k / 2) + 4 := by
  have hc := optimizedExponentCeiling_le k
  have hm := optimizedParameterCount_le_sqrt_half_add_one k
  omega
end AlmostLinear
end
section
namespace AlmostLinear
theorem optimizedParameterExponent_le_real (k : ℕ) (hk : 1 ≤ k) :
    ((2 * optimizedParameterCount k +
      balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * Real.sqrt (k : ℝ) + 2 := by
  by_cases hsmall : k ≤ 2
  · by_cases hkone : k = 1
    · subst k
      norm_num [optimizedParameterCount, balancedExponentCeiling]
      have hroot : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have hktwo : k = 2 := by omega
      subst k
      norm_num [optimizedParameterCount, balancedExponentCeiling]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith [hs2]
  · have hk3 : 3 ≤ k := by omega
    let m : ℕ := optimizedParameterCount k
    let t : ℝ := Real.sqrt ((k : ℝ) / 2)
    let c : ℕ := balancedExponentCeiling k m
    have hm2 : 2 ≤ m := by
      have hsq : k ≤ 2 * m ^ 2 := by
        simpa [m] using optimizedParameterCount_square k
      by_contra h
      have hmle : m ≤ 1 := by omega
      nlinarith
    have hmsq : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have hsq : k ≤ 2 * m ^ 2 := by
        simpa [m] using optimizedParameterCount_square k
      exact_mod_cast hsq
    have htSq : t ^ 2 = (k : ℝ) / 2 := by
      dsimp [t]
      exact Real.sq_sqrt (by positivity)
    have ht_le_m : t ≤ (m : ℝ) := by
      have harg : (k : ℝ) / 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      calc
        t ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt harg
        _ = (m : ℝ) := by rw [Real.sqrt_sq (by positivity)]
    have hm_le_t_add_one : (m : ℝ) ≤ t + 1 := by
      have hmNat := optimizedParameterCount_le_sqrt_half_add_one k
      have hmCast : (m : ℝ) ≤ (Nat.sqrt (k / 2) : ℝ) + 1 := by
        dsimp [m]
        exact_mod_cast hmNat
      have hroot : (Nat.sqrt (k / 2) : ℝ) ≤ Real.sqrt ((k / 2 : ℕ) : ℝ) :=
        Real.nat_sqrt_le_real_sqrt
      have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
      dsimp [t]
      calc
        (m : ℝ) ≤ (Nat.sqrt (k / 2) : ℝ) + 1 := hmCast
        _ ≤ Real.sqrt ((k / 2 : ℕ) : ℝ) + 1 := by linarith
        _ ≤ Real.sqrt ((k : ℝ) / 2) + 1 := by gcongr
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hd_nonneg : 0 ≤ (m : ℝ) - t := sub_nonneg.mpr ht_le_m
    have hd_le_one : (m : ℝ) - t ≤ 1 := by linarith
    have hd_sq : ((m : ℝ) - t) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hd_nonneg (show 0 ≤ 1 - ((m : ℝ) - t) by linarith)]
    have herror : 2 * ((m : ℝ) - t) ^ 2 / (m : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hmpos).2
      have hm2real : 2 ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    have hdecomp : 2 * (m : ℝ) + (k : ℝ) / (m : ℝ) =
        4 * t + 2 * ((m : ℝ) - t) ^ 2 / (m : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
      field_simp [hmne]
      nlinarith [htSq]
    have hbase : 2 * (m : ℝ) + (k : ℝ) / (m : ℝ) ≤ 4 * t + 1 := by
      rw [hdecomp]
      linarith
    have hc_le : c ≤ k / m + 1 := by
      dsimp [c, balancedExponentCeiling]
      split_ifs <;> omega
    have hcCast : (c : ℝ) ≤ ((k / m : ℕ) : ℝ) + 1 := by exact_mod_cast hc_le
    have hquot : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hexp : 2 * (m : ℝ) + (c : ℝ) ≤ 4 * t + 2 := by
      have haux : (c : ℝ) ≤ (k : ℝ) / (m : ℝ) + 1 := by linarith
      linarith
    have hfour : 4 * t = 2 * Real.sqrt 2 * Real.sqrt (k : ℝ) := by
      dsimp [t]
      rw [Real.sqrt_div (by positivity : 0 ≤ (k : ℝ))]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hs2ne]
      nlinarith
    have hfinal :
        (2 * (m : ℝ) + (c : ℝ)) ≤ 2 * Real.sqrt 2 * Real.sqrt (k : ℝ) + 2 := by
      rw [← hfour]
      exact hexp
    have hcast :
        ((2 * m + c : ℕ) : ℝ) = 2 * (m : ℝ) + (c : ℝ) := by norm_num
    simpa [m, c, Nat.cast_add, Nat.cast_mul] using hfinal
private theorem sqrt_eight_mul (x : ℝ) (_hx : 0 ≤ x) :
    Real.sqrt (8 * x) = 2 * Real.sqrt 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (8 : ℝ))]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith [hs2]
  rw [hs8]
theorem optimizedParameterExponent_le_real_pred (k : ℕ) (hk : 2 ≤ k) :
    ((2 * optimizedParameterCount k +
      balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) + 2 := by
  let m : ℕ := optimizedParameterCount k
  let c : ℕ := balancedExponentCeiling k m
  let e : ℕ := 2 * m + c
  have he_ge : 2 ≤ e := by
    dsimp [e, c]
    have hm : 1 ≤ m := optimizedParameterCount_pos k
    omega
  by_cases hsmall : k ≤ 8
  · have hsqNat : (e - 2) ^ 2 ≤ 8 * (k - 1) := by
      change (2 * optimizedParameterCount k +
        balancedExponentCeiling k (optimizedParameterCount k) - 2) ^ 2 ≤
        8 * (k - 1)
      interval_cases k <;> norm_num [optimizedParameterCount, balancedExponentCeiling]
    have hsqReal : ((e - 2 : ℕ) : ℝ) ^ 2 ≤ 8 * ((k : ℝ) - 1) := by
      have hsqCast : ((e - 2 : ℕ) : ℝ) ^ 2 ≤ 8 * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsqNat
      rw [Nat.cast_sub (by omega : 1 ≤ k)] at hsqCast
      simpa using hsqCast
    have hsub : ((e - 2 : ℕ) : ℝ) = (e : ℝ) - 2 := by
      rw [Nat.cast_sub he_ge]
      norm_num
    have hroot : (e : ℝ) - 2 ≤
        2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) := by
      have hkreal : 0 ≤ (k : ℝ) - 1 := by
        have hk1 : 1 ≤ k := by omega
        have hkcast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      rw [← hsub, ← sqrt_eight_mul ((k : ℝ) - 1) hkreal]
      exact Real.le_sqrt_of_sq_le hsqReal
    have hcast : (e : ℝ) =
        ((2 * optimizedParameterCount k +
          balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) := by
      simp [e, c, m]
    rw [← hcast]
    linarith
  · have hk9 : 9 ≤ k := by omega
    let q : ℕ := (k - 1) / 2
    let t : ℝ := Real.sqrt (((k : ℝ) - 1) / 2)
    have hmEq : m = Nat.sqrt q + 1 := by
      simp [m, q, optimizedParameterCount]
    have hqcast : (q : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
      have hkpos : 1 ≤ k := by omega
      calc
        (q : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 2 := by
          dsimp [q]
          exact Nat.cast_div_le
        _ = ((k : ℝ) - 1) / 2 := by simp [Nat.cast_sub hkpos]
    have hs_le_t : (Nat.sqrt q : ℝ) ≤ t := by
      dsimp [t]
      calc
        (Nat.sqrt q : ℝ) ≤ Real.sqrt (q : ℝ) := Real.nat_sqrt_le_real_sqrt
        _ ≤ Real.sqrt (((k : ℝ) - 1) / 2) := Real.sqrt_le_sqrt hqcast
    have ht_lt_succ : t < (Nat.sqrt q : ℝ) + 1 := by
      have hqplus : (((k : ℝ) - 1) / 2) < (q : ℝ) + 1 := by
        have hdiv : k - 1 < 2 * (q + 1) := by
          have hmod := Nat.mod_lt (k - 1) (by decide : 0 < 2)
          have heq : (k - 1) % 2 + 2 * q = k - 1 := by
            dsimp [q]
            exact Nat.mod_add_div (k - 1) 2
          omega
        have hcast : ((k - 1 : ℕ) : ℝ) < (2 * (q + 1) : ℕ) := by
          exact_mod_cast hdiv
        rw [Nat.cast_sub (by omega : 1 ≤ k)] at hcast
        have hcast' : (k : ℝ) - 1 < 2 * ((q : ℝ) + 1) := by
          simpa using hcast
        apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        simpa [mul_comm] using hcast'
      have hqroot : q + 1 ≤ (Nat.sqrt q + 1) ^ 2 := by
        have hs := Nat.lt_succ_sqrt' q
        nlinarith
      have hqrootReal : (q : ℝ) + 1 ≤ ((Nat.sqrt q : ℝ) + 1) ^ 2 := by
        exact_mod_cast hqroot
      have htpos : 0 ≤ ((k : ℝ) - 1) / 2 := by
        have hk1 : 1 ≤ k := by omega
        have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        positivity
      have hypos : 0 ≤ (Nat.sqrt q : ℝ) + 1 := by positivity
      dsimp [t]
      exact (Real.sqrt_lt htpos hypos).2 (hqplus.trans_le hqrootReal)
    have hm3 : 3 ≤ m := by
      have hq : 4 ≤ q := by dsimp [q]; omega
      have hs : 2 ≤ Nat.sqrt q := (Nat.le_sqrt).2 (by nlinarith)
      rw [hmEq]
      omega
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have htSq : t ^ 2 = ((k : ℝ) - 1) / 2 := by
      dsimp [t]
      apply Real.sq_sqrt
      have hk1 : 1 ≤ k := by omega
      have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hd0 : 0 ≤ (m : ℝ) - t := by
      rw [hmEq]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    have hd1 : (m : ℝ) - t ≤ 1 := by
      rw [hmEq]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    have hdSq : ((m : ℝ) - t) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hd0 (show 0 ≤ 1 - ((m : ℝ) - t) by linarith)]
    have herror : (2 * ((m : ℝ) - t) ^ 2 + 1) / (m : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hmpos).2
      have hm3real : 3 ≤ (m : ℝ) := by exact_mod_cast hm3
      nlinarith
    have hkIdentity : (k : ℝ) = 2 * t ^ 2 + 1 := by
      rw [htSq]
      ring
    have hdecomp : 2 * (m : ℝ) + (k : ℝ) / (m : ℝ) =
        4 * t + (2 * ((m : ℝ) - t) ^ 2 + 1) / (m : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
      field_simp [hmne]
      nlinarith [hkIdentity]
    have hbase : 2 * (m : ℝ) + (k : ℝ) / (m : ℝ) ≤ 4 * t + 1 := by
      rw [hdecomp]
      linarith
    have hc_le : c ≤ k / m + 1 := by
      dsimp [c, balancedExponentCeiling]
      split_ifs <;> omega
    have hcCast : (c : ℝ) ≤ ((k / m : ℕ) : ℝ) + 1 := by exact_mod_cast hc_le
    have hquot : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hexp : 2 * (m : ℝ) + (c : ℝ) ≤ 4 * t + 2 := by
      have haux : (c : ℝ) ≤ (k : ℝ) / (m : ℝ) + 1 := by linarith
      linarith
    have hfour : 4 * t = 2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) := by
      dsimp [t]
      rw [Real.sqrt_div (by linarith : 0 ≤ (k : ℝ) - 1)]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hs2ne]
      have hs2pow : (Real.sqrt 2) ^ 2 = 2 := by nlinarith [hs2]
      rw [hs2pow]
      ring
    have hfinal :
        (2 * (m : ℝ) + (c : ℝ)) ≤
          2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) + 2 := by
      rw [← hfour]
      exact hexp
    have hcast : (e : ℝ) =
        ((2 * optimizedParameterCount k +
          balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) := by
      simp [e, c, m]
    have hcast' : (e : ℝ) = 2 * (m : ℝ) + (c : ℝ) := by
      simp [e, c]
    rw [← hcast]
    simpa [hcast'] using hfinal
theorem optimizedParameterExponent_le_real_log (n : ℕ) (hn : 2 ≤ n) :
    ((2 * optimizedParameterCount (Nat.clog 2 n) +
      balancedExponentCeiling (Nat.clog 2 n)
        (optimizedParameterCount (Nat.clog 2 n)) : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2) + 2 := by
  let k : ℕ := Nat.clog 2 n
  have hkpos : 1 ≤ k := by
    dsimp [k]
    have h := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n)
    omega
  have hclog : k ≤ Nat.log 2 n + 1 := by
    dsimp [k]
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  by_cases hkone : k = 1
  · have hnle : n ≤ 2 := by
      have hle : Nat.clog 2 n ≤ 1 := by simpa [k] using hkone.le
      have hpow := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 hle
      simpa using hpow
    have hnEq : n = 2 := by omega
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hnEq]
    norm_num [optimizedParameterCount, balancedExponentCeiling]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hpred : k - 1 ≤ Nat.log 2 n := by omega
    have hpredCast : ((k - 1 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast hpred
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hpowNat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpowNat
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 n)
      hpow
    rw [Real.log_pow] at hlog
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using hlog)
    have hkreal : ((k - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      hpredCast.trans hnatlog
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    have hsqrt : Real.sqrt ((k : ℝ) - 1) ≤
        Real.sqrt (Real.log (n : ℝ) / Real.log 2) := by
      rw [← hkcast]
      exact Real.sqrt_le_sqrt hkreal
    have hbound := optimizedParameterExponent_le_real_pred k hk2
    have hcast :
        ((2 * optimizedParameterCount k +
          balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) =
            ((2 * optimizedParameterCount (Nat.clog 2 n) +
              balancedExponentCeiling (Nat.clog 2 n)
                (optimizedParameterCount (Nat.clog 2 n)) : ℕ) : ℝ) := by
      simp [k]
    rw [← hcast]
    calc
      ((2 * optimizedParameterCount k +
        balancedExponentCeiling k (optimizedParameterCount k) : ℕ) : ℝ) ≤
          2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) + 2 := hbound
      _ ≤ 2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2) + 2 := by
        gcongr
theorem optimizedParameterPower_le_real_log (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^
        ((2 * optimizedParameterCount (Nat.clog 2 n) +
          balancedExponentCeiling (Nat.clog 2 n)
            (optimizedParameterCount (Nat.clog 2 n)) : ℕ) : ℝ) ≤
      4 * (2 : ℝ) ^
        (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
  have he := optimizedParameterExponent_le_real_log n hn
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
  calc
    _ ≤ (2 : ℝ) ^
        (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2) + 2) := hpow
    _ = 4 * (2 : ℝ) ^
        (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num [Real.rpow_natCast]
      ring
end AlmostLinear
end


