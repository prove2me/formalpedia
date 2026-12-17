-- Prove2me | solution 1 for Young.Hybrid.exists_box_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T18:03:08.668829+00:00
-- url     : https://prove2.me/submissions/e41c70df-26a7-45bc-a52f-c9aceea08f71

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4b.hex_eb.Thm_Young_Hybrid_Y_facts
import Theorems.hex_9a.hex_e8.Thm_Young_Hybrid_clog_add_one_le
import Theorems.hex_00.hex_69.Thm_Young_Hybrid_exists_main_part_le
import Theorems.hex_ab.hex_fe.Thm_Young_Hybrid_exists_shiftTotal_le
import Theorems.hex_71.hex_4e.Thm_Young_Hybrid_kN_le
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_5f.hex_62.Thm_Young_Hybrid_norm_smallShift_le
import Theorems.hex_9a.hex_ba.Thm_Young_Hybrid_pow_clog_le_two_mul
import Theorems.hex_d3.hex_67.Thm_Young_Hybrid_rpow_mono_exp
import Theorems.hex_2a.hex_c3.Thm_Young_Hybrid_shiftBound_le
import Theorems.hex_1b.hex_83.Thm_Young_Hybrid_smallPart_eq_zero_of_lt_one
import Theorems.hex_14.hex_90.Thm_Young_Hybrid_smoothSumInf_diag_le
import Theorems.hex_73.hex_2d.Thm_Young_Hybrid_smoothSum_le_pieces
import Mathlib

/-!
# Theorem 1.6: the bound for one box

`S ≤ S_∞ − S_{≤Y}`, and `S_∞ − S_{≤Y}` is the diagonal of `S_∞`, minus the prefactor times the
main-term difference, plus `2 Re O₊′`, minus the shifted part of `S_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid





theorem small_piece {Q k Y N D Z η Csm S A : ℝ} (hCsm : 0 ≤ Csm) (hS : 0 ≤ S) (hQ : 1 ≤ Q)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hY : 0 ≤ Y) (hYQ : Y ≤ Q) (hD : 0 ≤ D) (hNA : N ≤ A)
    (hQZ : Q ≤ Z) (hQk : Q * k ≤ Z) (hkN : k * N ≤ Z) (hZ1 : 1 ≤ Z) (hη : 0 < η) :
    Csm * Q ^ η * Y ^ (2 * η) * (Y * k) ^ (3 * η) * (k * N) ^ (3 * η) * D * S ≤
      Csm * (Z ^ (40 * η) * (A / N * D)) * S := by
  have hZ0 : 0 < Z := by linarith
  have h1 : Q ^ η ≤ Z ^ η := Real.rpow_le_rpow (by linarith) hQZ hη.le
  have h2 : Y ^ (2 * η) ≤ Z ^ (2 * η) := Real.rpow_le_rpow hY (hYQ.trans hQZ) (by positivity)
  have hYk : Y * k ≤ Z := (mul_le_mul_of_nonneg_right hYQ (by linarith)).trans hQk
  have h3 : (Y * k) ^ (3 * η) ≤ Z ^ (3 * η) := Real.rpow_le_rpow (by positivity) hYk (by positivity)
  have h4 : (k * N) ^ (3 * η) ≤ Z ^ (3 * η) := Real.rpow_le_rpow (by positivity) hkN (by positivity)
  have hP : Q ^ η * Y ^ (2 * η) * (Y * k) ^ (3 * η) * (k * N) ^ (3 * η) ≤ Z ^ (40 * η) := by
    calc Q ^ η * Y ^ (2 * η) * (Y * k) ^ (3 * η) * (k * N) ^ (3 * η)
        ≤ Z ^ η * Z ^ (2 * η) * Z ^ (3 * η) * Z ^ (3 * η) := by gcongr
      _ = Z ^ (9 * η) := by
          rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0, ← Real.rpow_add hZ0]; congr 1; ring
      _ ≤ Z ^ (40 * η) := rpow_mono_exp hZ1 (by linarith)
  have hDA : D ≤ A / N * D := by
    have : 1 ≤ A / N := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  calc Csm * Q ^ η * Y ^ (2 * η) * (Y * k) ^ (3 * η) * (k * N) ^ (3 * η) * D * S
      = Csm * ((Q ^ η * Y ^ (2 * η) * (Y * k) ^ (3 * η) * (k * N) ^ (3 * η)) * D) * S := by ring
    _ ≤ Csm * (Z ^ (40 * η) * (A / N * D)) * S := by
        gcongr

theorem Pf_le {Q k T N B J V Z : ℝ} {n : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hB0 : 0 ≤ B) (hJ0 : 0 ≤ J) (hV : 0 < V) (hZ : Z = Q * k * T * N) (hBZ : B ≤ 146 * Z ^ 3)
    (hJZ : J ≤ 18 * Z ^ 3) :
    Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n ≤ 146 ^ 4 * 41 * (Z ^ 41 / V ^ n) := by
  have hZ1 : 1 ≤ Z := by
    rw [hZ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hQ hk) hT) hN
  have hkZ : k ≤ Z := by
    rw [hZ]
    have : k ≤ Q * k := le_mul_of_one_le_left (by linarith) hQ
    have : Q * k ≤ Q * k * T := le_mul_of_one_le_right (by positivity) hT
    have : Q * k * T ≤ Q * k * T * N := le_mul_of_one_le_right (by positivity) hN
    linarith
  have hNZ : N ≤ Z := by
    rw [hZ]
    have : 1 ≤ Q * k * T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ hk) hT
    nlinarith
  have hVn : 0 < V ^ n := by positivity
  have h1 : Q * k ^ 2 * T * N ^ 8 = Z * (k * N ^ 7) := by rw [hZ]; ring
  have h2 : k * N ^ 7 ≤ Z ^ 8 := by
    calc k * N ^ 7 ≤ Z * Z ^ 7 := by gcongr
      _ = Z ^ 8 := by ring
  have h3 : 2 * J + 5 ≤ 41 * Z ^ 3 := by
    have : 1 ≤ Z ^ 3 := one_le_pow₀ hZ1
    linarith
  rw [div_le_iff₀ hVn, h1]
  calc Z * (k * N ^ 7) * B ^ 4 * (2 * J + 5) ≤ Z * Z ^ 8 * (146 * Z ^ 3) ^ 4 * (41 * Z ^ 3) := by
        gcongr
    _ = 146 ^ 4 * 41 * Z ^ 24 := by ring
    _ ≤ 146 ^ 4 * 41 * Z ^ 41 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (by norm_num)) (by norm_num)
    _ = 146 ^ 4 * 41 * (Z ^ 41 / V ^ n) * V ^ n := by field_simp



end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Theorem 1.6 for one box**, with the parameters of the assembly as hypotheses. -/
theorem solution (w : YWeight) (Bw : ℝ) (hB : ∀ x, w.w x ≤ Bw) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N Y V Lam : ℝ) (k B J M : ℕ) (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
      (N₁ N₂ D Kc : ℝ), 1 ≤ Q → 1 ≤ k → 2 ≤ T → 1 ≤ N → N ≤ Q ^ 2 * k * T →
      0 < N₁ → 0 < N₂ → N ≤ 8 * (N₁ * N₂) → N₁ * N₂ ≤ N → BoxSupp α N₁ N₂ →
      (∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) →
      V = (Q * k * T * N) ^ η → Y = 128 * (N / (k * Q * T)) * V → Y ≤ Q / 4 → Lam = V / T →
      (∀ g, J₀ g ≤ J) → (∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g) →
      (∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g) →
      ⌊2 * Q⌋₊ ≤ B → ⌊N⌋₊ * ⌊N⌋₊ ≤ B → 1 ≤ B → (B : ℝ) ≤ 146 * (Q * k * T * N) ^ 3 →
      4 * 2 ^ (J + 1) / (k * Q) ≤ (B : ℝ) → 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B →
      ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J → J = Nat.clog 2 M → 1 ≤ M → (M : ℝ) ≤ 9 * (Q * k * T * N) ^ 3 →
      0 ≤ D →
      4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7) ≤ Kc → 8 * Y ^ 2 * k * T ≤ Kc →
      32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
      (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
        X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X)) →
      smoothSum w Q k T N α ≤
        C * ((Q * k * T * N) ^ (40 * η) * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D) +
          (Q * k * T * N) ^ 41 / V ^ n) * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cmn, hCmn, hmain⟩ := exists_main_part_le w Bw hB hη (by linarith) n
  obtain ⟨Cn, Cf, Kp, Cd, Cs, Cm, Iφ, hCn, hCf, hKp, hCd, hCs, hCm, hIφ, hshift⟩ :=
    exists_shiftTotal_le hη (by linarith : η < 1) w n
  obtain ⟨Csm, hCsm, hsmall⟩ := norm_smallShift_le w hη (by linarith : η < 1) hB
  obtain ⟨K₄, hK₄, hcl⟩ := clog_add_one_le hη
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set c1 := Cd * (2 * K₄ * 9) * (Cs * 146) * (2 * K₄) with hc1
  set c2 := Cn * (K₄ * 146) * 146 * 36 ^ 3 * Bw with hc2
  set c3 := 2 * Kp * Cf * 146 ^ 5 with hc3
  refine ⟨16 * Bw ^ 2 + Cmn * (1 + 146 ^ 4 * 41) + 2 * Iφ * (c1 * Cm) * (c2 + c3) + Csm,
    by positivity, ?_⟩
  intro Q T N Y V Lam k B J M J₀ α N₁ N₂ D Kc hQ hk hT hN hNA hN₁ hN₂ hN8 hNN hbox hα hV hY hYQ
    hLam hJ0J hJ0a hYc hBQ hBN hB1 hBZ hB4 hB4' hJN hJM hM1 hMZ hD hKcO hKcD hKcS hΔ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT1 hN
  set Z := Q * k * T * N with hZ
  set A := Q ^ 2 * k * T with hA
  set S := ∑ x ∈ pairs N, ‖α x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hV1 : 1 ≤ V := by rw [hV]; exact Real.one_le_rpow hZ1 hη.le
  have hV0 : 0 < V := by linarith
  obtain ⟨hY0, hQTY⟩ := Y_facts hQ hk hT1 hN hV1 hY
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  have hQk : Q * k ≤ Z := by
    have h1 : Q * k ≤ Q * k * T := le_mul_of_one_le_right (by positivity) hT1
    have h2 : Q * k * T ≤ Q * k * T * N := le_mul_of_one_le_right (by positivity) hN
    linarith
  -- the four pieces
  have hp := smoothSum_le_pieces w (ε := η) (B := B) (J := J) hQ0 hT0 hη (by linarith) hk hYQ α hα
    hBN hB4' hJN
  simp only at hp
  have hdg := smoothSumInf_diag_le w hQ0.le hT0 hB α (k := k) (N := N)
  have hm := hmain Q T N Y V Lam k B J M J₀ α N₁ N₂ D Kc hQ hk hT hN hNA hN₁ hN₂ hN8 hbox hα hV hY
    hYQ hLam hJ0J hJ0a hYc hBQ hBN hJM hM1 hMZ hD hKcO hKcD hΔ
  simp only at hm
  have hsh := hshift T Bw hT1 hB Q k hQ hk α N N₁ N₂ B J hN hN₁ hN₂ hbox hN8 hNN hB1 hB4 Lam Kc D
    hLam0 hD hKcS hΔ
  have hsb := shiftBound_le (n := n) hCn hCf hKp.le (zero_le_one.trans hCd) (zero_le_one.trans hCs) (zero_le_one.trans hCm) hBw hK₄ hη (by linarith) hcl hQ hk hT1
    hN hD hV hLam hJM hM1 hMZ hB1 hBZ
  have hsp : ‖smallPart w Q T N Y k α (shiftF w Q η k)‖ ≤
      Csm * (Z ^ (40 * η) * (A / N * D)) * S := by
    by_cases hY1 : 1 ≤ Y
    · refine (hsmall Q T N Y D k α hk hT0 hQ0 (by linarith) hY1 (by linarith) hD ?_).trans ?_
      · intro r hr hrY _ j hj U hU
        have hU1 : 1 ≤ U := by rcases hU with h | h | h <;> rw [h] <;> linarith
        have hU2 : U ≤ 2 * T := by rcases hU with h | h | h <;> rw [h] <;> linarith
        have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have hrk : 1 ≤ r * k := Nat.mul_le_mul hr hk
        have hb : (1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 * ((r * k : ℕ) : ℝ) * U ≤ Kc := by
          have h2j : (2 : ℝ) ^ j * r ≤ 2 * Y := by
            rw [le_div_iff₀ (by linarith)] at hj; linarith
          have h2 : ((2 : ℝ) ^ j) ^ 2 * r ≤ 4 * Y ^ 2 := by
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ j * r := by positivity
            have : ((2 : ℝ) ^ j) ^ 2 * r ≤ ((2 : ℝ) ^ j * r) ^ 2 := by
              have : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 * r := by positivity
              nlinarith
            nlinarith
          push_cast
          calc 1 * ((2 : ℝ) ^ j) ^ 2 * (r * k) * U = (((2 : ℝ) ^ j) ^ 2 * r) * k * U := by ring
            _ ≤ (4 * Y ^ 2) * k * (2 * T) := by gcongr
            _ = 8 * Y ^ 2 * k * T := by ring
            _ ≤ Kc := hKcD
        have := hΔ 1 ((2 : ℝ) ^ j) U 1 (r * k) le_rfl (one_le_pow₀ (by norm_num)) hU1 le_rfl hrk hb
          le_rfl
        simpa using this
      · exact small_piece hCsm hS0 hQ hk' hN hY0.le (by linarith) hD hNA hQZ
          hQk (kN_le hQ (by linarith) hT1 (by linarith)) hZ1 hη
    · push_neg at hY1
      rw [smallPart_eq_zero_of_lt_one w hY1, norm_zero]
      positivity
  -- collect
  set X := A / N * D with hX
  set Tot := Z ^ (40 * η) * (A + X) + Z ^ 41 / V ^ n with hTotD
  have hX0 : 0 ≤ X := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hP0 : 0 ≤ Z ^ 41 / V ^ n := by positivity
  have hZ40 : 1 ≤ Z ^ (40 * η) := Real.one_le_rpow hZ1 (by positivity)
  have fA : A ≤ Tot := by
    have : A ≤ Z ^ (40 * η) * A := le_mul_of_one_le_left hA0 hZ40
    have : 0 ≤ Z ^ (40 * η) * X := by positivity
    rw [hTotD, mul_add]; linarith
  have fX : Z ^ (40 * η) * X ≤ Tot := by
    have : 0 ≤ Z ^ (40 * η) * A := by positivity
    rw [hTotD, mul_add]; linarith
  have fM : Z ^ (30 * η) * (A + X) ≤ Tot := by
    have : Z ^ (30 * η) * (A + X) ≤ Z ^ (40 * η) * (A + X) :=
      mul_le_mul_of_nonneg_right (rpow_mono_exp hZ1 (by linarith)) (by positivity)
    rw [hTotD]; linarith
  have fP : Z ^ 41 / V ^ n ≤ Tot := by
    have : 0 ≤ Z ^ (40 * η) * (A + X) := by positivity
    rw [hTotD]; linarith
  have hJZ : (J : ℝ) ≤ 18 * Z ^ 3 := by
    have h1 : J < 2 ^ J := Nat.lt_two_pow_self
    have h2 := pow_clog_le_two_mul hM1
    rw [← hJM] at h2
    have : (J : ℝ) ≤ 2 * M := by exact_mod_cast (h1.le.trans h2)
    linarith
  have hPf := Pf_le (n := n) hQ hk' hT1 hN (by positivity) (by positivity) hV0 hZ hBZ hJZ
  -- the pieces against `Tot`
  have q1 : ‖∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
      ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ ≤ 16 * Bw ^ 2 * Tot * S := by
    refine hdg.trans ?_
    have e : 16 * Bw ^ 2 * Q ^ 2 * k * T * S = 16 * Bw ^ 2 * A * S := by rw [hA]; ring
    rw [e]; gcongr
  have q2 := hm.trans (show Cmn * (Z ^ (30 * η) * (A + X) +
      Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n) * S ≤
      Cmn * (1 + 146 ^ 4 * 41) * Tot * S by
    have : Z ^ (30 * η) * (A + X) + Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n ≤
        (1 + 146 ^ 4 * 41) * Tot := by
      have := hPf.trans (mul_le_mul_of_nonneg_left fP (by norm_num))
      linarith
    calc Cmn * (Z ^ (30 * η) * (A + X) + Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n) * S
        ≤ Cmn * ((1 + 146 ^ 4 * 41) * Tot) * S := by gcongr
      _ = Cmn * (1 + 146 ^ 4 * 41) * Tot * S := by ring)
  rw [← hc1, ← hc2, ← hc3] at hsb
  have q3 : 2 * ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) η t * hTot w Q T N η k B J α t‖ ≤
      2 * Iφ * (c1 * Cm) * (c2 + c3) * Tot * S := by
    have hc1' : 0 ≤ c1 := by positivity
    have hc2' : 0 ≤ c2 := by positivity
    have hc3' : 0 ≤ c3 := by positivity
    have h1 : c1 * Cm * (c2 * (Z ^ (40 * η) * X) + c3 * (Z ^ 41 / V ^ n)) ≤
        c1 * Cm * (c2 + c3) * Tot := by
      have : c2 * (Z ^ (40 * η) * X) + c3 * (Z ^ 41 / V ^ n) ≤ (c2 + c3) * Tot := by
        have := mul_le_mul_of_nonneg_left fX hc2'
        have := mul_le_mul_of_nonneg_left fP hc3'
        linarith
      calc c1 * Cm * (c2 * (Z ^ (40 * η) * X) + c3 * (Z ^ 41 / V ^ n))
          ≤ c1 * Cm * ((c2 + c3) * Tot) := by gcongr
        _ = c1 * Cm * (c2 + c3) * Tot := by ring
    have h2 := hsb.trans h1
    calc 2 * ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) η t * hTot w Q T N η k B J α t‖
        ≤ 2 * (Iφ * shiftBound Cn Cf Kp Cd Cs Cm η n T Bw Q k N B J Lam D * S) := by gcongr
      _ ≤ 2 * (Iφ * (c1 * Cm * (c2 + c3) * Tot) * S) := by gcongr
      _ = 2 * Iφ * (c1 * Cm) * (c2 + c3) * Tot * S := by ring
  have q4 : ‖smallPart w Q T N Y k α (shiftF w Q η k)‖ ≤ Csm * Tot * S :=
    hsp.trans (by gcongr)
  calc smoothSum w Q k T N α ≤ _ := hp
    _ ≤ 16 * Bw ^ 2 * Tot * S + Cmn * (1 + 146 ^ 4 * 41) * Tot * S +
        2 * Iφ * (c1 * Cm) * (c2 + c3) * Tot * S + Csm * Tot * S :=
      add_le_add (add_le_add (add_le_add q1 q2) q3) q4
    _ = _ := by ring
