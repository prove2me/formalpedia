-- Prove2me | Definitions.hex_e0.hex_f7.Def_ALMC_043
-- name    : ALMC_043
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:18:22.775586+00:00
-- url     : https://prove2.me/theorems/e0f7bccc-751d-57a7-b905-47247aab7ec0
-- title:
--   Almost-linear modular composition library, part 043
-- statement:
--   Part `ALMC_043` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.TwoPassLogBounds`, `Solutions.AL.OptimizedCompositionCost`, `Solutions.AL.OptimizedRealCost`, `Solutions.AL.OptimizedLogCost` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_036`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_f1.hex_be.Def_ALMC_036

section
namespace AlmostLinear
open DivisionFree.PolynomialArithmetic
universe u
theorem fastMonicReduction_cost_le_balancedPolynomial (n k : ℕ)
    (hn : n ≤ 2 ^ k) :
    (fastMonicReduction.{u} n).cost ≤ 268050 * n * (k + 1) ^ 2 := by
  have hp : 1 ≤ k + 1 := by omega
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hsize : 2 * n + 2 ≤ 2 ^ (k + 2) := by
    calc
      2 * n + 2 ≤ 2 * 2 ^ k + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 2
      _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpow) _
      _ = 2 ^ (k + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        ring
  have hlog : Nat.log 2 (2 * n + 2) ≤ k + 2 := by
    calc
      Nat.log 2 (2 * n + 2) ≤ Nat.log 2 (2 ^ (k + 2)) := Nat.log_mono_right hsize
      _ = k + 2 := by rw [Nat.log_pow]; norm_num
  have hB : Nat.log 2 (2 * n + 2) + 3 ≤ 5 * (k + 1) := by omega
  have hlogB : Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2 ≤ 6 * (k + 1) := by
    have hlt := Nat.log_lt_self 2
      (show Nat.log 2 (2 * n + 2) + 3 ≠ 0 by omega)
    omega
  have hfactor : 8935 * (Nat.log 2 (2 * n + 2) + 3) *
      (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) ≤
        268050 * (k + 1) ^ 2 := by
    calc
      _ ≤ 8935 * (5 * (k + 1)) * (6 * (k + 1)) := by gcongr
      _ ≤ 268050 * (k + 1) ^ 2 := by norm_num; nlinarith
  have hc := fastMonicReduction_cantor_cost_le.{u} n
  calc
    (fastMonicReduction.{u} n).cost ≤
        8935 * n * (Nat.log 2 (2 * n + 2) + 3) *
          (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := hc
    _ ≤ 268050 * n * (k + 1) ^ 2 := by
      have hf := Nat.mul_le_mul_left n hfactor
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hf
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
private theorem logOne_le_power (L k : ℕ) (hL : L ≤ 2 ^ k) :
    basisLogOne L ≤ k + 2 := by
  have h2 : 2 * L ≤ 2 ^ (k + 1) := by
    calc
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hL
      _ = _ := by rw [Nat.pow_succ]; ring
  have hlog := Nat.log_mono_right (b := 2) h2
  rw [Nat.log_pow (by decide)] at hlog
  unfold basisLogOne
  omega
private theorem tightLogBounds (L k m : ℕ) (hL : L ≤ 2 ^ k) (hm : m ≤ k + 1) :
    basisLogOne L ≤ k + 2 ∧
      basisLogTwo L ≤ Nat.log 2 (k + 2) + 3 ∧
      basisLogOne (3 * 2 ^ m * 2 ^ k) ≤ 2 * (k + 2) ∧
      basisLogTwo (3 * 2 ^ m * 2 ^ k) ≤ Nat.log 2 (k + 2) + 3 := by
  have hL₁ := logOne_le_power L k hL
  have hL₂ : basisLogTwo L ≤ Nat.log 2 (k + 2) + 3 := by
    have h := Nat.log_mono_right (b := 2) hL₁
    change Nat.log 2 (basisLogOne L) + 2 ≤ _
    omega
  have hW : 2 * (3 * 2 ^ m * 2 ^ k) < 2 ^ (m + k + 3) := by
    have hp : 0 < 2 ^ (m + k) := Nat.pow_pos (by decide)
    calc
      _ = 6 * 2 ^ (m + k) := by rw [Nat.pow_add]; ring
      _ < 8 * 2 ^ (m + k) := Nat.mul_lt_mul_of_pos_right (by decide) hp
      _ = _ := by rw [Nat.pow_add]; ring
  have hWlog := Nat.log_lt_of_lt_pow' (b := 2) (by omega : m + k + 3 ≠ 0) hW
  have hW₁ : basisLogOne (3 * 2 ^ m * 2 ^ k) ≤ 2 * (k + 2) := by
    unfold basisLogOne
    omega
  have hdouble : Nat.log 2 (2 * (k + 2)) + 2 = Nat.log 2 (k + 2) + 3 := by
    rw [Nat.mul_comm 2 (k + 2), Nat.log_mul_base (by decide) (by omega)]
  have hW₂ : basisLogTwo (3 * 2 ^ m * 2 ^ k) ≤ Nat.log 2 (k + 2) + 3 := by
    change Nat.log 2 (basisLogOne _) + 2 ≤ _
    rw [← hdouble]
    exact Nat.add_le_add_right (Nat.log_mono_right hW₁) 2
  exact ⟨hL₁, hL₂, hW₁, hW₂⟩
private theorem tightMulFactor_le_power (L k : ℕ) (hL : L ≤ 2 ^ k) :
    tightMulFactor L ≤ 893 * (k + 2) * (Nat.log 2 (k + 2) + 3) := by
  have hs := tightLogBounds L k 0 hL (by omega)
  unfold tightMulFactor
  gcongr
  · exact hs.1
  · exact hs.2.1
private theorem tightInverseFactor_le_power (k : ℕ) :
    tightInverseFactor (2 ^ k) ≤ 14296 * (k + 2) * (Nat.log 2 (k + 2) + 3) := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have harg : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hlog := Nat.log_mono_right (b := 2) harg
  rw [Nat.log_pow (by decide)] at hlog
  have hA : Nat.log 2 (2 ^ k + 1) + 3 ≤ 2 * (k + 2) := by omega
  have hB : Nat.log 2 (Nat.log 2 (2 ^ k + 1) + 3) + 2 ≤ Nat.log 2 (k + 2) + 3 := by
    have h := Nat.log_mono_right (b := 2) hA
    rw [Nat.mul_comm 2 (k + 2), Nat.log_mul_base (by decide) (by omega)] at h
    omega
  unfold tightInverseFactor
  calc
    _ ≤ 7148 * (2 * (k + 2)) * (Nat.log 2 (k + 2) + 3) := by gcongr
    _ = _ := by ring
theorem optimizedPrecision_log_quarter (k : ℕ) (hk : 128 ≤ k) :
    4 * basisLogOne (optimizedPrecision k) ≤ k + 2 ∧
      4 * (Nat.clog 2 (optimizedPrecision k) + 1) ≤ k + 2 := by
  let m := optimizedParameterCount k
  let c := balancedExponentCeiling k m
  let s := Nat.sqrt (k / 2)
  have hm8 : 8 ≤ m := by
    have hs := optimizedParameterCount_square k
    by_contra h
    have hm7 : m ≤ 7 := by omega
    have hpow := Nat.pow_le_pow_left hm7 2
    change k ≤ 2 * m ^ 2 at hs
    norm_num at hpow
    omega
  have hs8 : 8 ≤ s := by
    apply Nat.le_sqrt.mpr
    omega
  have hs2 := Nat.sqrt_le' (k / 2)
  have hd := Nat.div_mul_le_self k 2
  have hsprod := Nat.mul_le_mul_right s hs8
  have hms := optimizedParameterCount_le_sqrt_half_add_one k
  have hm16 : 16 * m ≤ k + 16 := by
    change m ≤ s + 1 at hms
    change s ^ 2 ≤ k / 2 at hs2
    nlinarith
  have hc : c ≤ k / m + 1 := by
    dsimp [c]
    unfold balancedExponentCeiling
    split_ifs <;> omega
  have hdiv := Nat.div_mul_le_self k m
  have hq8 := Nat.mul_le_mul_left (k / m) hm8
  have hc8 : 8 * c ≤ k + 8 := by nlinarith
  have hL : optimizedPrecision k ≤ 2 ^ (m + c) := by
    calc
      _ ≤ m * 2 ^ c := optimizedPrecision_le k
      _ ≤ 2 ^ m * 2 ^ c := Nat.mul_le_mul_right _ (nat_le_two_pow m)
      _ = _ := (Nat.pow_add _ _ _).symm
  have hA := logOne_le_power (optimizedPrecision k) (m + c) hL
  have hC := Nat.clog_le_of_le_pow hL
  constructor <;> omega
set_option maxHeartbeats 1000000 in
theorem optimizedRawCostFactor_large_bound (k : ℕ) (hk : 128 ≤ k) :
    optimizedRawCostFactor k ≤ 6_318_679 * optimizedPrecision k *
      (2 ^ optimizedParameterCount k) ^ 2 * (k + 2) ^ 5 *
        (Nat.log 2 (k + 2) + 3) ^ 2 := by
  let m := optimizedParameterCount k
  let L := optimizedPrecision k
  let a := 2 ^ m
  let p := k + 2
  let t := Nat.log 2 (k + 2) + 3
  let mf := tightMulFactor (2 ^ k)
  let iv := tightInverseFactor (2 ^ k)
  let lift := L + L * tightMulFactor L
  let step := 2_400_387 * L * a *
    basisCoordinateLogFactor L (3 * a * 2 ^ k) * (Nat.clog 2 L + 1)
  let inner := iv + (k + 2 * (m + 1)) * (3 * mf + 2)
  let seed := m + 1 + lift * inner
  let hankel := lift * (iv + mf)
  let prefixF := 7 * step + L
  let P := L * p ^ 3 * t ^ 2
  let Y := L * a * p ^ 4 * t ^ 2
  let X := L * a ^ 2 * p ^ 5 * t ^ 2
  have hm : 0 < m := optimizedParameterCount_pos k
  have hmk : m ≤ k := optimizedParameterCount_le k (by omega)
  have hL : 1 ≤ L := optimizedPrecision_pos k
  have hp : 130 ≤ p := by dsimp [p]; omega
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hm8 : 8 ≤ m := by
    have hs := optimizedParameterCount_square k
    by_contra h
    have hm7 : m ≤ 7 := by omega
    have hsq := Nat.pow_le_pow_left hm7 2
    change k ≤ 2 * m ^ 2 at hs
    norm_num at hsq
    omega
  have ha : 256 ≤ a := by
    calc
      256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm8
  have hpt : 2 ≤ p * t := by nlinarith only [hp, ht]
  have hlogs := tightLogBounds L k m (optimizedPrecision_le_capacity k) (by omega)
  have hmf : mf ≤ 893 * p * t := tightMulFactor_le_power _ k le_rfl
  have hiv : iv ≤ 14296 * p * t := tightInverseFactor_le_power k
  have hml : tightMulFactor L ≤ 893 * p * t :=
    tightMulFactor_le_power L k (optimizedPrecision_le_capacity k)
  have hlift : lift ≤ 894 * L * p * t := by
    calc
      _ ≤ L + L * (893 * p * t) := Nat.add_le_add_left (Nat.mul_le_mul_left L hml) L
      _ ≤ L * (p * t) + L * (893 * p * t) := by
        have h : L * 1 ≤ L * (p * t) := Nat.mul_le_mul_left L (by omega)
        exact Nat.add_le_add_right (by simpa using h) _
      _ = _ := by ring
  have htriple : 3 * mf + 2 ≤ 2680 * p * t := by nlinarith only [hmf, hpt]
  have hcount : k + 2 * (m + 1) ≤ 3 * p := by dsimp [p]; omega
  have hinner : inner ≤ 15188 * p ^ 2 * t := by
    calc
      _ ≤ 14296 * p * t + (3 * p) * (2680 * p * t) :=
        Nat.add_le_add hiv (Nat.mul_le_mul hcount htriple)
      _ ≤ 7148 * p ^ 2 * t + (3 * p) * (2680 * p * t) := by
        have h := Nat.mul_le_mul_right (7148 * p * t) hp
        nlinarith only [h]
      _ = _ := by ring
  have hpP : p ≤ P := by
    have hp3 : p ≤ p ^ 3 := by
      calc
        p = p ^ 1 := by simp
        _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      p = 1 * p * 1 := by simp
      _ ≤ L * p ^ 3 * t ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hL hp3) ht2
  have hseed : seed ≤ 13_578_073 * P := by
    calc
      _ ≤ p + (894 * L * p * t) * (15188 * p ^ 2 * t) := by
        dsimp [seed]
        exact Nat.add_le_add (by dsimp [p]; omega) (Nat.mul_le_mul hlift hinner)
      _ = p + 13_578_072 * P := by dsimp [P]; ring
      _ ≤ P + 13_578_072 * P := Nat.add_le_add_right hpP _
      _ = _ := by ring
  have hhankel : hankel ≤ 13_578_966 * P := by
    calc
      _ ≤ (894 * L * p * t) * (14296 * p * t + 893 * p * t) :=
        Nat.mul_le_mul hlift (Nat.add_le_add hiv hmf)
      _ = 13_578_966 * L * p ^ 2 * t ^ 2 := by ring
      _ ≤ 13_578_966 * L * p ^ 3 * t ^ 2 := by gcongr <;> omega
      _ = _ := by dsimp [P]; ring
  have hquarter := optimizedPrecision_log_quarter k hk
  have hAC : 16 * basisLogOne L * (Nat.clog 2 L + 1) ≤ p ^ 2 := by
    have h := Nat.mul_le_mul hquarter.1 hquarter.2
    change (4 * basisLogOne L) * (4 * (Nat.clog 2 L + 1)) ≤ p * p at h
    nlinarith only [h]
  have hH : basisCoordinateLogFactor L (3 * a * 2 ^ k) * (Nat.clog 2 L + 1) ≤
      2 * p * t ^ 2 * (basisLogOne L * (Nat.clog 2 L + 1)) := by
    calc
      _ ≤ basisLogOne L * t * (2 * p) * t * (Nat.clog 2 L + 1) := by
        unfold basisCoordinateLogFactor
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlogs.2.1) hlogs.2.2.1) hlogs.2.2.2)
      _ = _ := by ring
  have hstep : step ≤ 300_049 * L * a * p ^ 3 * t ^ 2 := by
    calc
      _ = (2_400_387 * L * a) *
          (basisCoordinateLogFactor L (3 * a * 2 ^ k) * (Nat.clog 2 L + 1)) := by
            dsimp [step]; ring
      _ ≤ (2_400_387 * L * a) *
          (2 * p * t ^ 2 * (basisLogOne L * (Nat.clog 2 L + 1))) :=
        Nat.mul_le_mul_left _ hH
      _ = (2 * 2_400_387) *
          (L * a * p * t ^ 2 * (basisLogOne L * (Nat.clog 2 L + 1))) := by ring
      _ ≤ (16 * 300_049) *
          (L * a * p * t ^ 2 * (basisLogOne L * (Nat.clog 2 L + 1))) :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ = (300_049 * L * a * p * t ^ 2) *
          (16 * basisLogOne L * (Nat.clog 2 L + 1)) := by ring
      _ ≤ (300_049 * L * a * p * t ^ 2) * p ^ 2 := Nat.mul_le_mul_left _ hAC
      _ = _ := by ring
  have hLcore : L ≤ L * a * p ^ 3 * t ^ 2 := by
    calc
      L = L * 1 * 1 ^ 3 * 1 ^ 2 := by simp
      _ ≤ _ := by gcongr <;> omega
  have hprefix : prefixF ≤ 2_100_344 * L * a * p ^ 3 * t ^ 2 := by
    calc
      _ ≤ 7 * (300_049 * L * a * p ^ 3 * t ^ 2) + L :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 7 hstep) L
      _ ≤ 7 * (300_049 * L * a * p ^ 3 * t ^ 2) + L * a * p ^ 3 * t ^ 2 :=
        Nat.add_le_add_left hLcore _
      _ = _ := by ring
  have hfour : 33280 * Y ≤ X := by
    have hmul : 33280 ≤ a * p := by nlinarith only [ha, hp]
    calc
      _ ≤ (a * p) * Y := Nat.mul_le_mul_right Y hmul
      _ = X := by dsimp [X, Y]; ring
  have hfirst : k * (3 * a * (seed + hankel)) ≤ 2_449 * X := by
    calc
      _ ≤ p * (3 * a * (13_578_073 * P + 13_578_966 * P)) :=
        Nat.mul_le_mul (by dsimp [p]; omega)
          (Nat.mul_le_mul_left _ (Nat.add_le_add hseed hhankel))
      _ = 81_471_117 * Y := by dsimp [P, Y]; ring
      _ ≤ 2_449 * (33280 * Y) := by omega
      _ ≤ 2_449 * X := Nat.mul_le_mul_left _ hfour
  have hprefixTotal : k * (3 * a * (k * prefixF)) ≤ 6_301_032 * X := by
    calc
      _ ≤ p * (3 * a * (p * (2_100_344 * L * a * p ^ 3 * t ^ 2))) :=
        Nat.mul_le_mul (by dsimp [p]; omega) (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (by dsimp [p]; omega) hprefix))
      _ = _ := by dsimp [X]; ring
  have hsecond : k * step ≤ 10 * X := by
    calc
      _ ≤ p * (300_049 * L * a * p ^ 3 * t ^ 2) :=
        Nat.mul_le_mul (by dsimp [p]; omega) hstep
      _ = 300_049 * Y := by dsimp [Y]; ring
      _ ≤ 10 * (33280 * Y) := by omega
      _ ≤ 10 * X := Nat.mul_le_mul_left _ hfour
  have hsmallX : p ^ 2 * t ≤ X := by
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hp25 : p ^ 2 ≤ p ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht12 : t ≤ t ^ 2 := by
      calc
        t = t ^ 1 := by simp
        _ ≤ t ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      p ^ 2 * t = 1 * 1 * p ^ 2 * t := by simp
      _ ≤ L * a ^ 2 * p ^ 5 * t ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL ha2) hp25) ht12
  have htarget : iv + k * (3 * mf + 2) ≤ 15_188 * X := by
    calc
      _ ≤ inner := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) iv
      _ ≤ 15188 * (p ^ 2 * t) := by simpa [Nat.mul_assoc] using hinner
      _ ≤ _ := Nat.mul_le_mul_left _ hsmallX
  change optimizedRawCostFactor k ≤ 6_318_679 * L * a ^ 2 * p ^ 5 * t ^ 2
  calc
    _ = (iv + k * (3 * mf + 2)) + k * (3 * a * (seed + hankel)) +
        k * (3 * a * (k * prefixF)) + k * step := by
      dsimp [optimizedRawCostFactor, seed, inner, hankel, prefixF, step,
        lift, iv, mf, m, L, a]
      ring
    _ ≤ 15_188 * X + 2_449 * X + 6_301_032 * X + 10 * X :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add htarget hfirst) hprefixTotal) hsecond
    _ ≤ 6_318_679 * X := by omega
    _ = _ := by dsimp [X]; ring
theorem optimizedRawCostFactor_bound (k : ℕ) :
    2 * optimizedRawCostFactor k + 268050 * (k + 1) ^ 2 ≤
      21_383_129 * optimizedParameterCount k * (k + 2) ^ 5 *
        (Nat.log 2 (k + 2) + 3) ^ 2 *
          2 ^ (2 * optimizedParameterCount k +
            balancedExponentCeiling k (optimizedParameterCount k)) := by
  by_cases hk : k < 128
  · exact optimizedRawCostFactor_small_bound k hk
  let m := optimizedParameterCount k
  let c := balancedExponentCeiling k m
  let p := k + 2
  let t := Nat.log 2 (k + 2) + 3
  let Z := m * 2 ^ (2 * m + c) * p ^ 5 * t ^ 2
  have hpow : (2 ^ m) ^ 2 = 4 ^ m := by
    calc
      (2 ^ m) ^ 2 = 2 ^ (m * 2) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (2 * m) := by rw [Nat.mul_comm m 2]
      _ = (2 ^ 2) ^ m := Nat.pow_mul _ _ _
      _ = _ := by norm_num
  have hsize : optimizedPrecision k * (2 ^ m) ^ 2 ≤ m * 2 ^ (2 * m + c) := by
    rw [hpow]
    exact optimizedPrecision_mul_four_pow_le k
  have hraw : optimizedRawCostFactor k ≤ 6_318_679 * Z := by
    calc
      _ ≤ 6_318_679 * optimizedPrecision k * (2 ^ m) ^ 2 * p ^ 5 * t ^ 2 :=
        optimizedRawCostFactor_large_bound k (by omega)
      _ = 6_318_679 * (optimizedPrecision k * (2 ^ m) ^ 2) * p ^ 5 * t ^ 2 := by ring
      _ ≤ 6_318_679 * (m * 2 ^ (2 * m + c)) * p ^ 5 * t ^ 2 := by gcongr
      _ = _ := by dsimp [Z]; ring
  have hm : 1 ≤ m := optimizedParameterCount_pos k
  have he : 1 ≤ 2 ^ (2 * m + c) := Nat.one_le_pow _ _ (by decide)
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hpowers : (k + 1) ^ 2 ≤ p ^ 5 := by
    calc
      _ ≤ p ^ 2 := Nat.pow_le_pow_left (by dsimp [p]; omega) 2
      _ ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
  have hsmall : (k + 1) ^ 2 ≤ Z := by
    calc
      _ = 1 * 1 * (k + 1) ^ 2 * 1 ^ 2 := by simp
      _ ≤ m * 2 ^ (2 * m + c) * p ^ 5 * t ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm he) hpowers)
          (Nat.one_le_pow _ _ ht)
  calc
    _ ≤ 2 * (6_318_679 * Z) + 268050 * Z :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hraw) (Nat.mul_le_mul_left _ hsmall)
    _ ≤ 21_383_129 * Z := by norm_num; omega
    _ = _ := by dsimp [Z, m, c, p, t]; ring
theorem optimizedModularCompositionCircuit_cost_le (R : Type u) [CommRing R] (n : ℕ) :
    (optimizedModularCompositionCircuit R n).cost ≤
      21_383_129 * n * optimizedParameterCount (Nat.clog 2 n) * (Nat.clog 2 n + 2) ^ 5 *
        (Nat.log 2 (Nat.clog 2 n + 2) + 3) ^ 2 *
          2 ^ (2 * optimizedParameterCount (Nat.clog 2 n) +
            balancedExponentCeiling (Nat.clog 2 n) (optimizedParameterCount (Nat.clog 2 n))) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : 0 < n := by omega
  let k := Nat.clog 2 n
  have hnN : n ≤ 2 ^ k := le_paddingSize n
  have hNn : 2 ^ k ≤ 2 * n := paddingSize_le_two_mul n hnpos
  have hdyadic := optimizedDyadicCompositionCircuit_cost_le R k
  have hmonic := fastMonicReduction_cost_le_balancedPolynomial.{u} n k hnN
  have hraw := optimizedRawCostFactor_bound k
  rw [optimizedModularCompositionCircuit_cost_of_pos n hnpos]
  calc
    _ ≤ 2 ^ k * optimizedRawCostFactor k + 268050 * n * (k + 1) ^ 2 :=
      Nat.add_le_add hdyadic hmonic
    _ ≤ (2 * n) * optimizedRawCostFactor k + 268050 * n * (k + 1) ^ 2 := by gcongr
    _ = n * (2 * optimizedRawCostFactor k + 268050 * (k + 1) ^ 2) := by ring
    _ ≤ n * (21_383_129 * optimizedParameterCount k * (k + 2) ^ 5 *
        (Nat.log 2 (k + 2) + 3) ^ 2 *
          2 ^ (2 * optimizedParameterCount k +
            balancedExponentCeiling k (optimizedParameterCount k))) :=
      Nat.mul_le_mul_left n hraw
    _ = _ := by dsimp [k]; ring
theorem universalOptimizedModularCompositionCircuit_cost_le (n : ℕ) :
    (universalOptimizedModularCompositionCircuit.{u} n).cost ≤
      21_383_129 * n * optimizedParameterCount (Nat.clog 2 n) * (Nat.clog 2 n + 2) ^ 5 *
        (Nat.log 2 (Nat.clog 2 n + 2) + 3) ^ 2 *
          2 ^ (2 * optimizedParameterCount (Nat.clog 2 n) +
            balancedExponentCeiling (Nat.clog 2 n) (optimizedParameterCount (Nat.clog 2 n))) :=
  optimizedModularCompositionCircuit_cost_le (ULift.{u} ℤ) n
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
theorem optimizedModularCompositionCircuit_cost_real
    (R : Type u) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    ((optimizedModularCompositionCircuit R n).cost : ℝ) ≤
      (85_532_516 : ℝ) * (n : ℝ) * (optimizedParameterCount (Nat.clog 2 n) : ℝ) *
        ((Nat.clog 2 n + 2 : ℕ) : ℝ) ^ 5 *
        ((Nat.log 2 (Nat.clog 2 n + 2) + 3 : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
  let k := Nat.clog 2 n
  let m := optimizedParameterCount k
  let e := 2 * m + balancedExponentCeiling k m
  let B : ℕ := n * m * (k + 2) ^ 5 * (Nat.log 2 (k + 2) + 3) ^ 2
  have hnat : (optimizedModularCompositionCircuit R n).cost ≤ 21_383_129 * B * 2 ^ e := by
    simpa only [B, e, k, m, Nat.mul_assoc] using optimizedModularCompositionCircuit_cost_le R n
  have hreal : ((optimizedModularCompositionCircuit R n).cost : ℝ) ≤
      (21_383_129 : ℝ) * (B : ℝ) * (2 : ℝ) ^ e := by
    exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ e ≤
      4 * (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
    simpa only [e, k, m, Real.rpow_natCast] using optimizedParameterPower_le_real_log n hn
  calc
    _ ≤ (21_383_129 : ℝ) * (B : ℝ) * (2 : ℝ) ^ e := hreal
    _ ≤ (21_383_129 : ℝ) * (B : ℝ) *
        (4 * (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      dsimp [B, m, k]
      push_cast
      ring
theorem universalOptimizedModularCompositionCircuit_cost_real (n : ℕ) (hn : 2 ≤ n) :
    ((universalOptimizedModularCompositionCircuit.{u} n).cost : ℝ) ≤
      (85_532_516 : ℝ) * (n : ℝ) * (optimizedParameterCount (Nat.clog 2 n) : ℝ) *
        ((Nat.clog 2 n + 2 : ℕ) : ℝ) ^ 5 *
        ((Nat.log 2 (Nat.clog 2 n + 2) + 3 : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) :=
  optimizedModularCompositionCircuit_cost_real (ULift.{u} ℤ) n hn
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
private theorem natLogTwo_le_realLog (x : ℕ) (hx : 0 < x) :
    (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
  have hpowNat : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpow : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpowNat
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 x) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using hlog)
private theorem optimizedParameterCount_sq_le (k : ℕ) :
    (optimizedParameterCount k : ℝ) ^ 2 ≤ (k : ℝ) + 2 := by
  let m := optimizedParameterCount k
  let t := Real.sqrt ((k : ℝ) / 2)
  have hmNat := optimizedParameterCount_le_sqrt_half_add_one k
  have hmCast : (m : ℝ) ≤ (Nat.sqrt (k / 2) : ℝ) + 1 := by
    dsimp [m]
    exact_mod_cast hmNat
  have hnatSqrt : (Nat.sqrt (k / 2) : ℝ) ≤ Real.sqrt ((k / 2 : ℕ) : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
  have hm : (m : ℝ) ≤ t + 1 := by
    dsimp [t]
    calc
      (m : ℝ) ≤ (Nat.sqrt (k / 2) : ℝ) + 1 := hmCast
      _ ≤ Real.sqrt ((k / 2 : ℕ) : ℝ) + 1 := by linarith
      _ ≤ Real.sqrt ((k : ℝ) / 2) + 1 := by gcongr
  have htSq : t ^ 2 = (k : ℝ) / 2 := by
    dsimp [t]
    exact Real.sq_sqrt (by positivity)
  have hquad : (2 * t) ^ 2 ≤ ((k : ℝ) / 2 + 1) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) / 2 - 1)]
  have htwot : 2 * t ≤ (k : ℝ) / 2 + 1 := by
    calc
      2 * t ≤ Real.sqrt (((k : ℝ) / 2 + 1) ^ 2) := Real.le_sqrt_of_sq_le hquad
      _ = (k : ℝ) / 2 + 1 := Real.sqrt_sq (by positivity)
  have hmsq : (m : ℝ) ^ 2 ≤ (t + 1) ^ 2 := by
    have hprod := mul_nonneg (by linarith : 0 ≤ t + 1 - (m : ℝ))
      (by positivity : 0 ≤ t + 1 + (m : ℝ))
    nlinarith
  nlinarith [htSq, htwot]
private theorem clog_add_two_le_log_real (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 3 := by
  let k := Nat.clog 2 n
  have hclog : k ≤ Nat.log 2 n + 1 := by
    dsimp [k]
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hc : (k : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog
  have hk : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
    linarith [natLogTwo_le_realLog n (by omega)]
  have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_num
  rw [hcast]
  linarith
private theorem natLogClog_le_realLogLog (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 (Nat.clog 2 n + 2) : ℝ) ≤
      Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 := by
  have harg := clog_add_two_le_log_real n hn
  have hargpos : 0 < (Nat.clog 2 n + 2 : ℕ) := by omega
  have hbase := natLogTwo_le_realLog (Nat.clog 2 n + 2) hargpos
  have hden : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmonotone :
      Real.log ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤
        Real.log (Real.log (n : ℝ) / Real.log 2 + 3) :=
    Real.log_le_log (by positivity) harg
  have hdiv := div_le_div_of_nonneg_right hmonotone (le_of_lt hden)
  linarith
theorem optimizedModularCompositionCircuit_cost_log_real
    (R : Type u) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    ((optimizedModularCompositionCircuit R n).cost : ℝ) ≤
      (85_532_516 : ℝ) * (n : ℝ) *
        Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) *
        (Real.log (n : ℝ) / Real.log 2 + 3) ^ 5 *
        (Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3) ^ 2 *
        (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
  let k := Nat.clog 2 n
  let m := optimizedParameterCount k
  let ell := Real.log (n : ℝ) / Real.log 2
  have hk : (k : ℝ) ≤ ell + 1 := by
    dsimp [k, ell]
    have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      apply Nat.clog_le_of_le_pow
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hc : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog
    linarith [natLogTwo_le_realLog n (by omega)]
  have hkp2 : (k : ℝ) + 2 ≤ ell + 3 := by linarith
  have hbase := optimizedModularCompositionCircuit_cost_real R n hn
  have hlogadd :
      (Nat.log 2 (Nat.clog 2 n + 2) : ℝ) + 3 ≤
        Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3 := by
    have h := natLogClog_le_realLogLog n hn
    linarith
  have hbaseArg : (Nat.clog 2 n + 2 : ℕ) ≤ (Real.log (n : ℝ) / Real.log 2 + 3) := by
    exact clog_add_two_le_log_real n hn
  have hmsq := optimizedParameterCount_sq_le (Nat.clog 2 n)
  have hmBound : (optimizedParameterCount (Nat.clog 2 n) : ℝ) ≤
      Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  calc
    _ ≤ (85_532_516 : ℝ) * (n : ℝ) *
        (optimizedParameterCount (Nat.clog 2 n) : ℝ) *
        ((Nat.clog 2 n + 2 : ℕ) : ℝ) ^ 5 *
        ((Nat.log 2 (Nat.clog 2 n + 2) + 3 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := hbase
    _ ≤ _ := by
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      have hm0 : 0 ≤ (optimizedParameterCount (Nat.clog 2 n) : ℝ) := by positivity
      have harg0 : 0 ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by positivity
      have hlog0 : 0 ≤ ((Nat.log 2 (Nat.clog 2 n + 2) + 3 : ℕ) : ℝ) := by positivity
      have hpow0 : 0 ≤ (2 : ℝ) ^ (2 * Real.sqrt 2 *
          Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by positivity
      have harg' : ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤
          Real.log (n : ℝ) / Real.log 2 + 3 := by exact_mod_cast (clog_add_two_le_log_real n hn)
      gcongr
      exact_mod_cast hlogadd
theorem universalOptimizedModularCompositionCircuit_cost_log_real
    (n : ℕ) (hn : 2 ≤ n) :
    ((universalOptimizedModularCompositionCircuit.{u} n).cost : ℝ) ≤
      (85_532_516 : ℝ) * (n : ℝ) *
        Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) *
        (Real.log (n : ℝ) / Real.log 2 + 3) ^ 5 *
        (Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3) ^ 2 *
        (2 : ℝ) ^ (2 * Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ) / Real.log 2)) := by
  simpa only [universalOptimizedModularCompositionCircuit_eq (ULift.{u} ℤ)] using
    optimizedModularCompositionCircuit_cost_log_real (ULift.{u} ℤ) n hn
end AlmostLinear
end


