-- Prove2me | solution 1 for Young.Hybrid.exists_main_part_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:54:01.435558+00:00
-- url     : https://prove2.me/submissions/75d565d6-f999-40d4-ac5d-d5c3a276e1c1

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
import Theorems.hex_bf.hex_1b.Thm_Young_Hybrid_RD_eq_zero_of_lt_one
import Theorems.hex_4f.hex_c7.Thm_Young_Hybrid_ROm_eq_zero_of_lt_one
import Theorems.hex_4b.hex_eb.Thm_Young_Hybrid_Y_facts
import Theorems.hex_87.hex_f0.Thm_Young_Hybrid_aSmall_eq_zero_of_lt_one
import Theorems.hex_9d.hex_7b.Thm_Young_Hybrid_card_allPrim_le
import Theorems.hex_b9.hex_e9.Thm_Young_Hybrid_card_pairs_le_sq
import Theorems.hex_9a.hex_e8.Thm_Young_Hybrid_clog_add_one_le
import Theorems.hex_e0.hex_de.Thm_Young_Hybrid_exists_D_total_le
import Theorems.hex_f8.hex_c3.Thm_Young_Hybrid_exists_Om_total_le
import Theorems.hex_b1.hex_f0.Thm_Young_Hybrid_exists_far_main_le
import Theorems.hex_f4.hex_1a.Thm_Young_Hybrid_exists_main_diag_le
import Theorems.hex_71.hex_4e.Thm_Young_Hybrid_kN_le
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_49.hex_db.Thm_Young_Hybrid_norm_main_diff_le
import Theorems.hex_2c.hex_09.Thm_Young_Hybrid_pairSumR_eq_zero
import Theorems.hex_db.hex_27.Thm_Young_Hybrid_rpow_le_pow_mul
import Theorems.hex_d3.hex_67.Thm_Young_Hybrid_rpow_mono_exp
import Mathlib

/-!
# Theorem 1.6: the main-term difference, with the parameters of the assembly

With `Y = 128 (N/(kQT)) V` and `Λ = V/T`, the main-term difference times the prefactor `Qk w̃(1) E(1)`
is `≪ Z^{30η} (Q²kT + (Q²kT/N) D) ‖α‖²` plus a far part `≪ Qk²T N⁸ B⁴ (2J+5) / Vⁿ`, where
`Z = QkTN`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid









theorem QY_le {Q T N V Y D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hV : 1 ≤ V) (hY : Y = 128 * (N / (k * Q * T)) * V) (hD : 0 ≤ D) :
    Q * k * (D / (k * Y)) ≤ Q ^ 2 * k * T / N * D := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : Q * k * (D / (k * Y)) = Q ^ 2 * k * T / N * D / (128 * V) := by
    rw [hY]; field_simp
  rw [e]
  refine div_le_self (by positivity) (by nlinarith)



theorem YkN_le {Q T N k Y : ℝ} (hQ : 1 ≤ Q) (hk : 0 ≤ k) (hT : 1 ≤ T) (hN : 0 ≤ N) (hY : 0 ≤ Y)
    (hYQ : Y ≤ Q) : Y * k * N ≤ Q * k * T * N := by
  have h1 : Y * k * N ≤ Q * k * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYQ hk) hN
  have h2 : Q * k * N ≤ Q * k * N * T := le_mul_of_one_le_right (by positivity) hT
  calc Y * k * N ≤ Q * k * N * T := h1.trans h2
    _ = Q * k * T * N := by ring

theorem main_piece1 {Q k T N Y V Z η C₁ Bw Cm S A : ℝ} (hCm : 0 ≤ Cm) (hC₁ : 0 ≤ C₁)
    (hBw : 0 ≤ Bw) (hS : 0 ≤ S) (hY0 : 0 < Y) (hQTY : Q * k * T * Y = 128 * N * V) (hNA : N ≤ A)
    (hN : 0 ≤ N) (hV : V = Z ^ η) (hYZ : Y ≤ Z) (hkN0 : 0 ≤ k * N) (hkN : k * N ≤ Z) (hZ1 : 1 ≤ Z)
    (hη : 0 < η) :
    Q * k * Cm * (C₁ * Bw * T * Y ^ (1 + 2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η * S) ≤
      Cm * (128 * C₁ * Bw) * (Z ^ (30 * η) * A) * S := by
  have hZ0 : 0 < Z := by linarith
  have hkNη : (k * N) ^ η ≤ Z ^ η := Real.rpow_le_rpow hkN0 hkN hη.le
  have hkN2η : ((k * N) ^ 2) ^ η ≤ Z ^ ((2 : ℕ) * η) :=
    rpow_le_pow_mul 2 (by positivity) hZ1 hη.le (pow_le_pow_left₀ hkN0 hkN 2)
  have hY2η : Y ^ (2 * η) ≤ Z ^ (2 * η) := Real.rpow_le_rpow hY0.le hYZ (by positivity)
  have p1 : V * Y ^ (2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η ≤ Z ^ (30 * η) := by
    calc V * Y ^ (2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η
        ≤ Z ^ η * Z ^ (2 * η) * Z ^ η * Z ^ ((2 : ℕ) * η) := by
          rw [hV]; gcongr
      _ = Z ^ (6 * η) := by
          rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0, ← Real.rpow_add hZ0]; congr 1; push_cast; ring
      _ ≤ Z ^ (30 * η) := rpow_mono_exp hZ1 (by linarith)
  have e : Q * k * Cm * (C₁ * Bw * T * Y ^ (1 + 2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η * S) =
      Cm * (128 * C₁ * Bw) * (N * (V * Y ^ (2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η)) * S := by
    rw [Real.rpow_add hY0, Real.rpow_one]
    linear_combination (Cm * C₁ * Bw * Y ^ (2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η * S) * hQTY
  rw [e]
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have : N * (V * Y ^ (2 * η) * (k * N) ^ η * ((k * N) ^ 2) ^ η) ≤ Z ^ (30 * η) * A := by
    rw [mul_comm (Z ^ (30 * η))]
    exact mul_le_mul hNA p1 (by positivity) (by linarith)
  gcongr

theorem main_piece2 {Q k Y N D Z η C₂ Bw Cm S A : ℝ} (hCm : 0 ≤ Cm) (hC₂ : 0 ≤ C₂)
    (hBw : 0 ≤ Bw) (hS : 0 ≤ S) (hQY : Q * k * (D / (k * Y)) ≤ A / N * D)
    (hQY0 : 0 ≤ Q * k * (D / (k * Y))) (hYkN0 : 0 ≤ Y * k * N) (hYkN : Y * k * N ≤ Z)
    (hN : 0 ≤ N) (hNZ : N ≤ Z) (hZ1 : 1 ≤ Z) (hη : 0 < η) :
    Q * k * Cm * (C₂ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * N ^ η * S) ≤
      Cm * (C₂ * Bw) * (Z ^ (30 * η) * (A / N * D)) * S := by
  have hZ0 : 0 < Z := by linarith
  have e : Q * k * Cm * (C₂ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * N ^ η * S) =
      Cm * (C₂ * Bw) * ((Y * k * N) ^ (10 * η) * N ^ η * (Q * k * (D / (k * Y)))) * S := by ring
  rw [e]
  have hYkNη : (Y * k * N) ^ (10 * η) ≤ Z ^ (10 * η) := Real.rpow_le_rpow hYkN0 hYkN (by positivity)
  have hNη : N ^ η ≤ Z ^ η := Real.rpow_le_rpow hN hNZ hη.le
  have h2 : (Y * k * N) ^ (10 * η) * N ^ η ≤ Z ^ (30 * η) := by
    calc (Y * k * N) ^ (10 * η) * N ^ η ≤ Z ^ (10 * η) * Z ^ η := by gcongr
      _ = Z ^ (11 * η) := by rw [← Real.rpow_add hZ0]; congr 1; ring
      _ ≤ Z ^ (30 * η) := rpow_mono_exp hZ1 (by linarith)
  have : (Y * k * N) ^ (10 * η) * N ^ η * (Q * k * (D / (k * Y))) ≤ Z ^ (30 * η) * (A / N * D) :=
    mul_le_mul h2 hQY hQY0 (by positivity)
  gcongr

theorem main_piece3 {Q k Y N D Z η C₃ Bw Cm S A Lc Jc W₀ K₄ : ℝ} (hCm : 0 ≤ Cm) (hC₃ : 0 ≤ C₃)
    (hBw : 0 ≤ Bw) (hS : 0 ≤ S) (hQY : Q * k * (D / (k * Y)) ≤ A / N * D)
    (hQY0 : 0 ≤ Q * k * (D / (k * Y))) (hYkN0 : 0 ≤ Y * k * N) (hYkN : Y * k * N ≤ Z)
    (hN : 0 ≤ N) (hNZ : N ≤ Z) (hZ1 : 1 ≤ Z) (hη : 0 < η) (hK₄ : 0 ≤ K₄)
    (hLc0 : 0 ≤ Lc) (hLc : Lc ≤ 2 * K₄ * Z ^ ((2 : ℕ) * η))
    (hJc0 : 0 ≤ Jc) (hJc : Jc ≤ 2 * K₄ * 9 * Z ^ ((3 : ℕ) * η))
    (hW0 : 0 ≤ W₀) (hW : W₀ ≤ 256 * Z ^ η) :
    Q * k * Cm * (2 * (Lc * Jc * (C₃ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * W₀) *
      N ^ η * S)) ≤
      Cm * (2 * ((2 * K₄) * (2 * K₄ * 9) * C₃ * Bw * 256)) * (Z ^ (30 * η) * (A / N * D)) * S := by
  have hZ0 : 0 < Z := by linarith
  have e : Q * k * Cm * (2 * (Lc * Jc * (C₃ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * W₀) *
      N ^ η * S)) = Cm * (2 * (C₃ * Bw)) *
        ((Lc * Jc * W₀ * (Y * k * N) ^ (10 * η) * N ^ η) * (Q * k * (D / (k * Y)))) * S := by ring
  rw [e]
  have hYkNη : (Y * k * N) ^ (10 * η) ≤ Z ^ (10 * η) := Real.rpow_le_rpow hYkN0 hYkN (by positivity)
  have hNη : N ^ η ≤ Z ^ η := Real.rpow_le_rpow hN hNZ hη.le
  have h3 : Lc * Jc * W₀ * (Y * k * N) ^ (10 * η) * N ^ η ≤
      (2 * K₄) * (2 * K₄ * 9) * 256 * Z ^ (30 * η) := by
    calc Lc * Jc * W₀ * (Y * k * N) ^ (10 * η) * N ^ η
        ≤ (2 * K₄ * Z ^ ((2 : ℕ) * η)) * (2 * K₄ * 9 * Z ^ ((3 : ℕ) * η)) * (256 * Z ^ η) *
          Z ^ (10 * η) * Z ^ η := by gcongr
      _ = (2 * K₄) * (2 * K₄ * 9) * 256 * Z ^ (17 * η) := by
          rw [show (17 * η) = (2 : ℕ) * η + (3 : ℕ) * η + η + 10 * η + η by push_cast; ring,
            Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0]
          ring
      _ ≤ (2 * K₄) * (2 * K₄ * 9) * 256 * Z ^ (30 * η) := by
          exact mul_le_mul_of_nonneg_left (rpow_mono_exp hZ1 (by linarith)) (by positivity)
  have : (Lc * Jc * W₀ * (Y * k * N) ^ (10 * η) * N ^ η) * (Q * k * (D / (k * Y))) ≤
      ((2 * K₄) * (2 * K₄ * 9) * 256 * Z ^ (30 * η)) * (A / N * D) :=
    mul_le_mul h3 hQY hQY0 (by positivity)
  calc Cm * (2 * (C₃ * Bw)) * ((Lc * Jc * W₀ * (Y * k * N) ^ (10 * η) * N ^ η) *
          (Q * k * (D / (k * Y)))) * S
      ≤ Cm * (2 * (C₃ * Bw)) * (((2 * K₄) * (2 * K₄ * 9) * 256 * Z ^ (30 * η)) * (A / N * D)) *
          S := by gcongr
    _ = _ := by ring

theorem main_piece4 {Q k T N B J V Lam K₀ Cf Cm S a p : ℝ} {n : ℕ} (hCm : 0 ≤ Cm)
    (hK₀ : 0 ≤ K₀) (hCf : 0 ≤ Cf) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hk : 0 ≤ k) (hT : 0 < T) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (hJ : 0 ≤ J) (hV : 0 < V) (hTL : T ^ n * Lam ^ n = V ^ n)
    (ha0 : 0 ≤ a) (ha : a ≤ B ^ 2) (hp0 : 0 ≤ p) (hp : p ≤ N ^ 2) :
    Q * k * Cm * (2 * ((N * (B * (a * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
      (Cf * T / T ^ n / Lam ^ n) * (p * S))) ≤
      Cm * (2 * (K₀ * Cf)) * (Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n) * S := by
  have hVn : 0 < V ^ n := by positivity
  have e : Cf * T / T ^ n / Lam ^ n = Cf * T / V ^ n := by rw [div_div, hTL]
  rw [e]
  calc Q * k * Cm * (2 * ((N * (B * (a * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
        (Cf * T / V ^ n) * (p * S)))
      ≤ Q * k * Cm * (2 * ((N * (B * (B ^ 2 * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
        (Cf * T / V ^ n) * (N ^ 2 * S))) := by gcongr
    _ = Cm * (2 * (K₀ * Cf)) * (Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n) * S := by
        field_simp



end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **The main-term difference with the assembly parameters.** -/
theorem solution (w : YWeight) (Bw : ℝ) (hB : ∀ x, w.w x ≤ Bw) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N Y V Lam : ℝ) (k B J M : ℕ) (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
      (N₁ N₂ D Kc : ℝ), 1 ≤ Q → 1 ≤ k → 2 ≤ T → 1 ≤ N → N ≤ Q ^ 2 * k * T →
      0 < N₁ → 0 < N₂ → N ≤ 8 * (N₁ * N₂) → BoxSupp α N₁ N₂ →
      (∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) →
      V = (Q * k * T * N) ^ η → Y = 128 * (N / (k * Q * T)) * V → Y ≤ Q / 4 → Lam = V / T →
      (∀ g, J₀ g ≤ J) → (∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g) →
      (∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g) →
      ⌊2 * Q⌋₊ ≤ B → ⌊N⌋₊ * ⌊N⌋₊ ≤ B → J = Nat.clog 2 M → 1 ≤ M →
      (M : ℝ) ≤ 9 * (Q * k * T * N) ^ 3 → 0 ≤ D →
      4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7) ≤ Kc → 8 * Y ^ 2 * k * T ≤ Kc →
      (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
        X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X)) →
      let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
      ‖((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1‖ *
        ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ ≤
      C * ((Q * k * T * N) ^ (30 * η) * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D) +
        Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n) * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hdiag⟩ := exists_main_diag_le hη hη1
  obtain ⟨C₂, hC₂, hDt⟩ := exists_D_total_le hη hη1
  obtain ⟨C₃, hC₃, hOt⟩ := exists_Om_total_le hη hη1
  obtain ⟨Cf, K₀, hCf, hK₀, hfar⟩ := exists_far_main_le w n
  obtain ⟨K₄, hK₄, hcl⟩ := clog_add_one_le hη
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set Cm : ℝ := ‖mellinW w 1‖ * ‖eProd 1‖ with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨Cm * (128 * C₁ * Bw + C₂ * Bw + 2 * ((2 * K₄) * (2 * K₄ * 9) * C₃ * Bw * 256) +
    2 * (K₀ * Cf)), by positivity, ?_⟩
  intro Q T N Y V Lam k B J M J₀ α N₁ N₂ D Kc hQ hk hT hN hNA hN₁ hN₂ hN8 hbox hα hV hY hYQ hLam
    hJ0J hJ0a hYc hBQ hBN hJM hM1 hMZ hD hKcO hKcD hΔ Minf
  -- basic facts
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT1 hN
  set Z := Q * k * T * N with hZ
  set A := Q ^ 2 * k * T with hA
  set S := ∑ x ∈ pairs N, ‖α x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hV1 : 1 ≤ V := by rw [hV]; exact Real.one_le_rpow hZ1 hη.le
  obtain ⟨hY0, hQTY⟩ := Y_facts hQ hk hT1 hN hV1 hY
  have hYZ : Y ≤ Q := by linarith
  have hkN : (k : ℝ) * N ≤ Z := kN_le hQ (by linarith) hT1 (by linarith)
  have hYkN : Y * k * N ≤ Z := YkN_le hQ (by linarith) hT1 (by linarith) hY0.le hYZ
  have hQY := QY_le hQ hk hT1 hN hV1 hY hD
  have hZη : ∀ a b : ℝ, a ≤ b → Z ^ a ≤ Z ^ b := fun a b h ↦ rpow_mono_exp hZ1 h
  have hZp : ∀ a : ℝ, 0 ≤ Z ^ a := fun a ↦ by positivity
  -- the split
  have hsplit := norm_main_diff_le w J₀ α hα hk0 (by linarith : Y ≤ 2 * Q) hBQ hBN (J := J) (T := T)
  simp only at hsplit
  -- diagonal pieces
  have hab : ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
      ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      C₁ * Bw * T * Y ^ (1 + 2 * η) * ((k : ℝ) * N) ^ η * (((k : ℝ) * N) ^ 2) ^ η * S := by
    by_cases hY1 : 1 ≤ Y
    · exact hdiag w T Bw (by linarith) hB Q Y k B N α hk0 hY1 hN
    · push_neg at hY1
      simp only [aSmall_eq_zero_of_lt_one hY1, RD_eq_zero_of_lt_one w hY1, mul_zero, sum_const_zero,
        norm_zero, add_zero]
      positivity
  have hd : ‖pairSumR N α (RD w T Y k B)‖ ≤
      C₂ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * N ^ η * S := by
    by_cases hY1 : 1 ≤ Y
    · exact hDt w T Bw hT hB Y k hY1 hk N α B D Kc hN
        ((Nat.floor_le_floor (by linarith : Y ≤ 2 * Q)).trans hBQ) hD hKcD hΔ
    · push_neg at hY1
      rw [pairSumR_eq_zero fun g m₁ m₂ ↦ RD_eq_zero_of_lt_one w hY1 k B g m₁ m₂, norm_zero]
      positivity
  set Lc : ℝ := ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) with hLc
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * (N₁ * N₂))) with hW₀
  have ho : ‖pairSumR N α (ROm w Q T Y k B J₀)‖ ≤
      Lc * ((J + 2 : ℕ) : ℝ) * (C₃ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * W₀) *
        N ^ η * S := by
    by_cases hY1 : 1 ≤ Y
    · exact hOt w T Bw hT hB Q Y k J J₀ (by linarith) hY1 hk hJ0J N α B D Kc N₁ N₂ hN hN₁ hN₂
        hbox ((Nat.floor_le_floor (by linarith : Y ≤ 2 * Q)).trans hBQ) hD hKcO hΔ
    · push_neg at hY1
      rw [pairSumR_eq_zero fun g m₁ m₂ ↦ ROm_eq_zero_of_lt_one w hY1 k B J₀ g m₁ m₂, norm_zero]
      positivity
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  have hf := hfar N Q T Y Lam k B J J₀ α N₁ N₂ (by linarith) (by linarith) hLam0 hk0 hN hbox hJ0J
    hJ0a hYc
  have hZ0 : 0 < Z := by linarith
  have hCc : ‖((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1‖ = Q * k * Cm := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hCm]
    ring
  rw [hCc]
  have hQk0 : 0 ≤ Q * k * Cm := by positivity
  have hQY0 : 0 ≤ Q * k * (D / (k * Y)) := by positivity
  have hE1 := main_piece1 hCm0 hC₁ hBw hS0 hY0 hQTY hNA (by linarith) hV (hYZ.trans hQZ)
    (by positivity) hkN hZ1 hη (C₁ := C₁) (Bw := Bw) (S := S) (T := T) (Q := Q)
  have hE2 := main_piece2 hCm0 hC₂ hBw hS0 hQY hQY0 (by positivity) hYkN (by linarith) hNZ hZ1 hη
    (C₂ := C₂)
  -- the logarithmic factors of S_{∞,2}
  have hN2 : (1 : ℕ) ≤ ⌊N⌋₊ * ⌊N⌋₊ := by
    have : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
    exact Nat.mul_le_mul this this
  have hLcb : Lc ≤ 2 * K₄ * Z ^ ((2 : ℕ) * η) := by
    have h1 := hcl _ hN2
    have h2 : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ η ≤ Z ^ ((2 : ℕ) * η) := by
      refine rpow_le_pow_mul 2 (by positivity) hZ1 hη.le ?_
      push_cast
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ N)
      have hf0 : (0 : ℝ) ≤ ⌊N⌋₊ := by positivity
      calc (⌊N⌋₊ : ℝ) * ⌊N⌋₊ ≤ N * N := mul_le_mul this this hf0 (by linarith)
        _ ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul hNZ hNZ (by linarith) (by linarith)
    have h3 : Lc ≤ 2 * ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 1 : ℕ) : ℝ) := by
      rw [hLc]; push_cast; linarith
    calc Lc ≤ 2 * (K₄ * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ η) := h3.trans (by linarith)
      _ ≤ 2 * (K₄ * Z ^ ((2 : ℕ) * η)) := by gcongr
      _ = 2 * K₄ * Z ^ ((2 : ℕ) * η) := by ring
  have hJb : ((J + 2 : ℕ) : ℝ) ≤ 2 * K₄ * 9 * Z ^ ((3 : ℕ) * η) := by
    have h1 := hcl M hM1
    rw [← hJM] at h1
    have h2 : (M : ℝ) ^ η ≤ 9 * Z ^ ((3 : ℕ) * η) := by
      calc (M : ℝ) ^ η ≤ (9 * Z ^ 3) ^ η := Real.rpow_le_rpow (by positivity) hMZ hη.le
        _ = 9 ^ η * (Z ^ 3) ^ η := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 9 * Z ^ ((3 : ℕ) * η) := by
            rw [← Real.rpow_natCast (Z) 3, ← Real.rpow_mul hZ0.le]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hη1)
              (by positivity)
    have h3 : ((J + 2 : ℕ) : ℝ) ≤ 2 * ((J + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((J + 2 : ℕ) : ℝ) ≤ 2 * (K₄ * (M : ℝ) ^ η) := h3.trans (by linarith)
      _ ≤ 2 * (K₄ * (9 * Z ^ ((3 : ℕ) * η))) := by gcongr
      _ = 2 * K₄ * 9 * Z ^ ((3 : ℕ) * η) := by ring
  have hW₀b : W₀ ≤ 256 * Z ^ η := by
    rw [hW₀, ← hV]
    refine max_le (by linarith) ?_
    have e : Y * T * k * Q = 128 * N * V := by rw [← hQTY]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h8 : 128 * N * V ≤ 128 * (8 * (N₁ * N₂)) * V :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hE3 := main_piece3 hCm0 hC₃ hBw hS0 hQY hQY0 (by positivity) hYkN (by linarith) hNZ hZ1 hη
    (by linarith) (by positivity) hLcb (by positivity) hJb (by positivity) hW₀b (Q := Q) (k := k)
  -- the far part
  have hTL : T ^ n * Lam ^ n = V ^ n := by rw [← mul_pow, hLam]; field_simp
  have hE4 := main_piece4 hCm0 hK₀ hCf hS0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by positivity) (by positivity) (by linarith) hTL (by positivity) (card_allPrim_le B)
    (by positivity) (card_pairs_le_sq (by linarith : (0 : ℝ) ≤ N)) (Q := Q) (k := k)
    (J := (J : ℝ)) (B := (B : ℝ)) (N := N) (T := T) (Lam := Lam) (V := V) (n := n)
  -- combine
  have hmain := mul_le_mul_of_nonneg_left hsplit hQk0
  set X := ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
      ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ with hX
  set Pf : ℝ := Q * k ^ 2 * T * N ^ 8 * B ^ 4 * (2 * J + 5) / V ^ n with hPf
  set Tot : ℝ := Z ^ (30 * η) * (A + A / N * D) + Pf with hTot
  have hPf0 : 0 ≤ Pf := by positivity
  have hZA : Z ^ (30 * η) * A ≤ Tot := by
    have : 0 ≤ Z ^ (30 * η) * (A / N * D) := by positivity
    rw [hTot, mul_add]; linarith
  have hZAD : Z ^ (30 * η) * (A / N * D) ≤ Tot := by
    have : 0 ≤ Z ^ (30 * η) * A := by positivity
    rw [hTot, mul_add]; linarith
  have hPT : Pf ≤ Tot := by
    have : 0 ≤ Z ^ (30 * η) * (A + A / N * D) := by positivity
    rw [hTot]; linarith
  have s1 := hE1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZA (by positivity)) hS0)
  have s2 := hE2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZAD (by positivity)) hS0)
  have s3 := hE3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZAD (by positivity)) hS0)
  have s4 := hE4.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPT (by positivity)) hS0)
  have hd' := hd
  have hX' : X ≤ C₁ * Bw * T * Y ^ (1 + 2 * η) * ((k : ℝ) * N) ^ η * (((k : ℝ) * N) ^ 2) ^ η * S :=
    hab
  calc Q * k * Cm * ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖
      ≤ Q * k * Cm * (X + ‖pairSumR N α (RD w T Y k B)‖ + 2 * ‖pairSumR N α (ROm w Q T Y k B J₀)‖ +
          2 * ‖pairSumR N α (Rfar w Q T Y k B J J₀)‖) := hmain
    _ ≤ Q * k * Cm * ((C₁ * Bw * T * Y ^ (1 + 2 * η) * ((k : ℝ) * N) ^ η *
            (((k : ℝ) * N) ^ 2) ^ η * S) +
          (C₂ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * N ^ η * S) +
          2 * (Lc * ((J + 2 : ℕ) : ℝ) * (C₃ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * W₀) *
            N ^ η * S) +
          2 * ((N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) * S))) := by
        refine mul_le_mul_of_nonneg_left ?_ hQk0
        exact add_le_add (add_le_add (add_le_add hX' hd) (mul_le_mul_of_nonneg_left ho (by norm_num)))
          (mul_le_mul_of_nonneg_left hf (by norm_num))
    _ = Q * k * Cm * (C₁ * Bw * T * Y ^ (1 + 2 * η) * ((k : ℝ) * N) ^ η *
            (((k : ℝ) * N) ^ 2) ^ η * S) +
          Q * k * Cm * (C₂ * Bw * (Y * k * N) ^ (10 * η) * (D / (k * Y)) * N ^ η * S) +
          Q * k * Cm * (2 * (Lc * ((J + 2 : ℕ) : ℝ) * (C₃ * Bw * (Y * k * N) ^ (10 * η) *
            (D / (k * Y)) * W₀) * N ^ η * S)) +
          Q * k * Cm * (2 * ((N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) * S))) := by ring
    _ ≤ Cm * (128 * C₁ * Bw) * Tot * S + Cm * (C₂ * Bw) * Tot * S +
          Cm * (2 * ((2 * K₄) * (2 * K₄ * 9) * C₃ * Bw * 256)) * Tot * S +
          Cm * (2 * (K₀ * Cf)) * Tot * S :=
        add_le_add (add_le_add (add_le_add s1 s2) s3) s4
    _ = _ := by rw [hTot, hPf, hA, hZ]; ring
