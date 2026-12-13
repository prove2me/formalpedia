-- Prove2me | Definitions.hex_7f.hex_21.Def_VSubmissionRecordOneNinthPrimeScale
-- name    : VSubmissionRecordOneNinthPrimeScale
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:25:24.362963+00:00
-- url     : https://prove2.me/theorems/7f21183f-0396-5d42-aca5-5cbc347b2d32
-- title:
--   Van der Waerden module Submission.Record.OneNinthPrimeScale
-- statement:
--   Module `Submission.Record.OneNinthPrimeScale` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_b6.hex_a9.Def_VSubmissionRecordFixedParameters
import Definitions.hex_01.hex_a5.Def_VSubmissionOAICombinatoricsProgressionColoringPrimeScale
import Definitions.hex_b3.hex_70.Def_VSubmissionOAICombinatoricsProgressionColoringGenericAsymptotics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

variable [cfg : FixedCoeff]

open Filter Topology

/-- Prime-power scale for the `4194303967198445607/33554432000000000000` construction, with dimension
`ceil(k^(a))`. This deliberately does not reuse the baseline
`c = 1/100000` scale record. -/
structure OneNinthPrimeScale (k : ℕ) where
  k_lower : 3 ≤ k
  D : ℕ
  hD : D = ⌈(k : ℝ) ^ (fcA : ℝ)⌉₊
  P : ℕ
  e : ℕ
  prime : P.Prime
  prime_lower : 2 * k < P
  prime_upper : P ≤ 8 * k ^ 2
  exponent_pos : 0 < e
  qD_nonzero : (P ^ e) ^ D ≠ 0
  q_lower : (k : ℝ) ^ (fcC * (k : ℝ) / D) ≤ (P ^ e : ℕ)
  q_upper : ((P ^ e : ℕ) : ℝ) ≤
    8 * (k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / D)

theorem exists_oneNinthPrimeScale {k : ℕ} (hk : 3 ≤ k) :
    Nonempty (OneNinthPrimeScale k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let D := ⌈(k : ℝ) ^ (fcA : ℝ)⌉₊
  have hDpos : 0 < D := by
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ (fcA : ℝ) :=
      Real.one_le_rpow hkR fcApos.le
    have hceil : (1 : ℝ) ≤ (D : ℝ) := le_trans hpow (Nat.le_ceil _)
    exact_mod_cast hceil
  have hx : 1 ≤ (k : ℝ) ^ (fcC * (k : ℝ) / D) := by
    apply Real.one_le_rpow hkR
    have := fcCpos
    positivity
  have hk2 : 2 ≤ k := by omega
  obtain ⟨P, hP, hkP, hPk⟩ :=
    OAI.QuantitativeVanDerWaerden.Parameters.exists_prime_above (by omega : 2 ≤ 2 * k)
  have hPk' : P ≤ 8 * k ^ 2 := by nlinarith [hPk]
  obtain ⟨e, he, helow, heup⟩ :=
    OAI.QuantitativeVanDerWaerden.Parameters.exists_power_near hP.two_le hx
  refine ⟨{
    k_lower := hk
    D := D
    hD := rfl
    P := P
    e := e
    prime := hP
    prime_lower := hkP
    prime_upper := hPk'
    exponent_pos := he
    qD_nonzero := pow_ne_zero D (pow_ne_zero e hP.ne_zero)
    q_lower := ?_
    q_upper := ?_
  }⟩
  · simpa only [Nat.cast_pow] using helow
  · calc
      ((P ^ e : ℕ) : ℝ) ≤ (P : ℝ) * ((k : ℝ) ^ (fcC * (k : ℝ) / D)) := heup
      _ ≤ (8 * (k : ℝ) ^ 2) * ((k : ℝ) ^ (fcC * (k : ℝ) / D)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPk') (by positivity)
      _ = 8 * (k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / D) := by ring

namespace OneNinthPrimeScale

noncomputable def q {k : ℕ} (s : OneNinthPrimeScale k) : ℕ := s.P ^ s.e

theorem q_eq_pow {k : ℕ} (s : OneNinthPrimeScale k) : s.q = s.P ^ s.e := rfl

instance (k : ℕ) (s : OneNinthPrimeScale k) : NeZero (s.q ^ s.D) := ⟨s.qD_nonzero⟩

variable {k : ℕ} (s : OneNinthPrimeScale k)

theorem two_le : 2 ≤ s.q := by
  rw [s.q_eq_pow]
  exact s.prime.isPrimePow.pow (Nat.ne_of_gt s.exponent_pos) |>.two_le

/-- The selected modulus has the exact group-size lower bound needed by the
cyclic transfer. -/
theorem groupSize_lower :
    (k : ℝ) ^ (fcC * (k : ℝ)) ≤ (s.q ^ s.D : ℕ) := by
  have hk : 2 ≤ k := Nat.le_trans (by decide) s.k_lower
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _))
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hkpos.le _) s.q_lower
    (show (0 : ℝ) ≤ s.D by positivity)
  have hleft : ((k : ℝ) ^ (fcC * (k : ℝ) / s.D)) ^ (s.D : ℝ) =
      (k : ℝ) ^ (fcC * (k : ℝ)) := by
    rw [← Real.rpow_mul hkpos.le]
    congr 1
    field_simp [hDpos.ne']
  rw [hleft] at hraise
  simpa only [Real.rpow_natCast, Nat.cast_pow, q_eq_pow] using hraise

theorem log_upper :
    Real.log (s.q : ℝ) ≤ (fcC) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
      5 * Real.log k := by
  have hk : 2 ≤ k := Nat.le_trans (by decide) s.k_lower
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hDpow : (k : ℝ) ^ (fcA : ℝ) ≤ s.D := by
    rw [s.hD]
    exact Nat.le_ceil _
  have hqNat : 0 < s.q := by have := s.two_le; omega
  have hqpos : (0 : ℝ) < s.q := by exact_mod_cast hqNat
  have hqlog := Real.log_le_log hqpos s.q_upper
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD0 : (0 : ℝ) < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _))
  have hrpowpos : 0 < (k : ℝ) ^ (fcC * (k : ℝ) / s.D) :=
    Real.rpow_pos_of_pos hkpos _
  have hsecond : (k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / s.D) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hkne) hrpowpos.ne'
  have hupper : Real.log (8 * (k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / s.D)) =
      Real.log 8 + 2 * Real.log k + (fcC * (k : ℝ) / s.D) * Real.log k := by
    rw [show 8 * (k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / s.D) =
        8 * ((k : ℝ) ^ 2 * (k : ℝ) ^ (fcC * (k : ℝ) / s.D)) by ring,
      Real.log_mul (by norm_num) hsecond,
      Real.log_mul (pow_ne_zero 2 hkne) hrpowpos.ne',
      Real.log_pow (k : ℝ) 2, Real.log_rpow hkpos]
    ring
  rw [hupper] at hqlog
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlog8 : Real.log 8 ≤ 3 * Real.log k := by
    have hk8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast s.k_lower
      nlinarith
    have h := Real.log_le_log (by norm_num) hk8
    rw [Real.log_pow] at h
    exact h
  have hratio : fcC * (k : ℝ) / s.D ≤ (fcC) * (k : ℝ) ^ ((1 - fcA) : ℝ) := by
    have hpow : (k : ℝ) ^ (fcA : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) = k := by
      rw [← Real.rpow_add hkpos]
      rw [show fcA + (1 - fcA) = 1 by ring, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hDpow
      (Real.rpow_nonneg (show (0 : ℝ) ≤ k by positivity) ((1 - fcA) : ℝ))
    apply (div_le_iff₀ hD0).2
    rw [hpow] at hmul
    linarith [mul_le_mul_of_nonneg_left hmul fcCpos.le]
  have hterm := mul_le_mul_of_nonneg_right hratio hklog
  calc
    Real.log (s.q : ℝ) ≤ Real.log 8 + 2 * Real.log k +
        (fcC * (k : ℝ) / s.D) * Real.log k := hqlog
    _ ≤ 5 * Real.log k + (fcC) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
      have hsmall : Real.log 8 + 2 * Real.log k ≤ 5 * Real.log k := by linarith
      nlinarith [hsmall, hterm]
    _ = (fcC) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
        5 * Real.log k := by ring

/-- The additive prime-factor overhead is absorbed into any fixed positive
fraction of the `k^(1-a) log k` scale. -/
theorem eventually_log_upper {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (s.q : ℝ) ≤ (fcC + η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
  have hpow := OAI.QuantitativeVanDerWaerden.Scaling.eventually_rpow_le
    (a := 0) (b := (1 - fcA)) (C := 5) (eps := η)
    (by linarith [fcAlt]) (by norm_num) hη
  filter_upwards [hpow] with k hpow
  intro s
  have hk : 2 ≤ k := Nat.le_trans (by decide) s.k_lower
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hklog : 0 ≤ Real.log k := Real.log_nonneg hkR
  have hsmall : 5 ≤ η * (k : ℝ) ^ ((1 - fcA) : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hpow
  have hadd := mul_le_mul_of_nonneg_right hsmall hklog
  have hbase := s.log_upper
  calc
    Real.log (s.q : ℝ) ≤ (fcC) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
        5 * Real.log k := hbase
    _ ≤ (fcC + η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
      nlinarith [hadd]

end OneNinthPrimeScale

end OAI.QuantitativeVanDerWaerden


