-- Prove2me | solution 1 for FactorialHypergraph.transference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:41.485074+00:00
-- url     : https://prove2.me/submissions/192f2ff9-4188-48d6-8060-060ad66f201a

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Theorems.hex_c6.hex_28.Thm_FactorialHypergraph_card_goodSet_ge
import Theorems.hex_2c.hex_3e.Thm_FactorialHypergraph_CoveringSystem_modulus_pos
import Theorems.hex_af.hex_1b.Thm_FactorialHypergraph_RainbowCover_modulus_pos
import Theorems.hex_2b.hex_8b.Thm_FactorialHypergraph_log_factorial_succ_ge


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
set_option maxHeartbeats 1000000
namespace FactorialHypergraph
theorem _root_.solution (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C : RainbowCover L,
      (C.modulus : ℝ) ≤ ((L + 1).factorial : ℝ) ^ (1 - η) →
      ((L + 1).factorial : ℝ) ^ (η / 2) / (100 * Real.log L) ≤ ((goodSet L).card : ℝ) := by
  refine ⟨max 8 ⌈Real.exp (2 + 6 / η)⌉₊, ?_⟩
  intro L hL C hM
  have hL8 : 8 ≤ L := le_trans (le_max_left _ _) hL
  have hLexp : Real.exp (2 + 6 / η) ≤ (L : ℝ) := by
    have h1 : (⌈Real.exp (2 + 6 / η)⌉₊ : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hL
    exact le_trans (Nat.le_ceil _) h1
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogL : 2 + 6 / η ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hLexp
    rwa [Real.log_exp] at this
  have hlogL1 : (1 : ℝ) ≤ Real.log L := by
    have : (0 : ℝ) < 6 / η := by positivity
    linarith
  -- notation
  set Xn : ℕ := (L + 1).factorial with hXn
  set X : ℝ := (Xn : ℝ) with hX
  have hXnpos : 0 < Xn := (L+1).factorial_pos
  have hXpos : (0 : ℝ) < X := by rw [hX]; exact_mod_cast hXnpos
  have hLR : (8:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL8
  -- the modulus of the auxiliary progression
  set P : ℕ := C.modulus * primorial L with hPdef
  have hPpos : 0 < P := Nat.mul_pos C.modulus_pos (primorial_pos L)
  have hW4 : ((primorial L : ℕ) : ℝ) ≤ 4 ^ L := by exact_mod_cast primorial_le_4_pow L
  have hPle : (P : ℝ) ≤ X ^ (1 - η) * 4 ^ L := by
    have hcast : ((P : ℕ) : ℝ) = (C.modulus : ℝ) * ((primorial L : ℕ) : ℝ) := by
      rw [hPdef]; push_cast; ring
    rw [hcast]
    exact mul_le_mul hM hW4 (by positivity) (by positivity)
  -- a lower bound for log X
  have hlogX : (L:ℝ) * Real.log L - 2 * L ≤ Real.log X := by
    rw [hX, hXn]; exact log_factorial_succ_ge (by omega)
  -- the key exponential inequality `4^(L+1) ≤ X^(η/2)`
  have hlog4 : Real.log 4 < 1.4 := by
    have h2 := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h4]; linarith
  have hkey : (4:ℝ) ^ (L+1) ≤ X ^ (η/2) := by
    have h4 : (4:ℝ)^(L+1) = Real.exp (Real.log 4 * ((L:ℝ)+1)) := by
      rw [← Real.rpow_natCast (4:ℝ) (L+1), Real.rpow_def_of_pos (by norm_num)]
      push_cast; ring_nf
    have hXr : X ^ (η/2) = Real.exp (Real.log X * (η/2)) := Real.rpow_def_of_pos hXpos _
    rw [h4, hXr, Real.exp_le_exp]
    have h6 : (6/η : ℝ) ≤ Real.log L - 2 := by linarith
    have hmul : (L:ℝ) * (6/η) ≤ (L:ℝ) * (Real.log L - 2) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    have hLX : (L:ℝ) * (6/η) ≤ Real.log X := by nlinarith
    have hhalf : (0:ℝ) < η/2 := by linarith
    have hstep : (L:ℝ) * (6/η) * (η/2) ≤ Real.log X * (η/2) :=
      mul_le_mul_of_nonneg_right hLX (le_of_lt hhalf)
    have hval : (L:ℝ) * (6/η) * (η/2) = 3 * L := by field_simp; ring
    nlinarith
  -- consequently `P ≤ X/4`
  have hXhalf : X ^ (1 - η) * X ^ (η/2) = X ^ (1 - η/2) := by
    rw [← Real.rpow_add hXpos]; ring_nf
  have hPX : (P:ℝ) * 4 ≤ X := by
    have h1 : (P:ℝ) * 4 ≤ X ^ (1 - η) * 4 ^ L * 4 := by linarith
    have h2 : (4:ℝ) ^ L * 4 = 4 ^ (L+1) := by ring
    have h3 : X ^ (1 - η) * (4 ^ L * 4) ≤ X ^ (1 - η) * X ^ (η/2) := by
      apply mul_le_mul_of_nonneg_left (by rw [h2]; exact hkey) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    have h4 : X ^ (1 - η/2) ≤ X := by
      have hX1 : (1:ℝ) ≤ X := by
        rw [hX]; exact_mod_cast hXnpos
      calc X ^ (1 - η/2) ≤ X ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    nlinarith [hXhalf]
  -- the number of usable terms of the progression
  have hXn4 : 4 * L.factorial ≤ Xn := by
    rw [hXn, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  set D : ℕ := Xn - 2 * L.factorial with hD
  have hcastD : (D:ℝ) = X - 2 * (L.factorial : ℝ) := by
    rw [hD, hX]
    push_cast [Nat.cast_sub (by omega : 2 * L.factorial ≤ Xn)]
    ring
  have hfacX : 4 * (L.factorial : ℝ) ≤ X := by
    rw [hX]; exact_mod_cast hXn4
  have hDX : X / 2 ≤ (D:ℝ) := by rw [hcastD]; linarith
  have h2PDR : 2 * (P:ℝ) ≤ (D:ℝ) := by linarith
  have h2PD : 2 * P ≤ D := by exact_mod_cast h2PDR
  have hdiv2 : 2 ≤ D / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
  set m : ℕ := D / P - 2 with hm
  have hmP : m * P ≤ D - 2 * P := by
    have h1 : m * P = (D / P) * P - 2 * P := by rw [hm, Nat.sub_mul]
    have h2 : (D / P) * P ≤ D := Nat.div_mul_le_self _ _
    omega
  have hmbound : 2 * L.factorial + 2 * P + m * P ≤ Xn := by omega
  have hcard : m ≤ (goodSet L).card := card_goodSet_ge (by omega) C m hmbound
  -- the resulting lower bound
  have hPbound : (P:ℝ) * 4 ≤ X ^ (1 - η/2) := by
    have h2 : (4:ℝ) ^ L * 4 = 4 ^ (L+1) := by ring
    have h3 : X ^ (1 - η) * (4 ^ L * 4) ≤ X ^ (1 - η) * X ^ (η/2) :=
      mul_le_mul_of_nonneg_left (by rw [h2]; exact hkey)
        (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    nlinarith [hXhalf]
  have hXsplit : X ^ (1 - η/2) * X ^ (η/2) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hSpos : (0:ℝ) < X ^ (η/2) := Real.rpow_pos_of_pos hXpos _
  have hbig : 2 * X ^ (η/2) * (P:ℝ) ≤ (D:ℝ) := by
    have e1 : 2 * X ^ (η/2) * (P:ℝ) = ((P:ℝ) * 4) * (X ^ (η/2) / 2) := by ring
    have e2 : X ^ (1 - η/2) * (X ^ (η/2) / 2) = X / 2 := by linear_combination hXsplit / 2
    have step : ((P:ℝ) * 4) * (X ^ (η/2) / 2) ≤ X ^ (1 - η/2) * (X ^ (η/2) / 2) :=
      mul_le_mul_of_nonneg_right hPbound (by positivity)
    rw [e1]
    linarith
  have hdivR : (D:ℝ)/(P:ℝ) - 1 ≤ ((D / P : ℕ) : ℝ) := by
    have hlt : D < (D / P + 1) * P := by
      have h1 := Nat.div_add_mod D P
      have h2 : D % P < P := Nat.mod_lt _ hPpos
      have h3 : (D / P + 1) * P = P * (D / P) + P := by ring
      omega
    have hPR : (0:ℝ) < (P:ℝ) := by exact_mod_cast hPpos
    have hltR : (D:ℝ) < (((D / P : ℕ) : ℝ) + 1) * (P:ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hPR]
    linarith
  have hmR : X ^ (η/2) ≤ (m:ℝ) := by
    have hPR : (0:ℝ) < (P:ℝ) := by exact_mod_cast hPpos
    have hcastm : (m:ℝ) = ((D / P : ℕ) : ℝ) - 2 := by
      rw [hm]; push_cast [Nat.cast_sub hdiv2]; ring
    have hdd : 2 * X ^ (η/2) ≤ (D:ℝ)/(P:ℝ) := by
      rw [le_div_iff₀ hPR]; linarith
    have h4le : (4:ℝ) ≤ 4 ^ (L+1) := by
      calc (4:ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (L+1) := by
            apply pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [hkey, hdivR, hcastm]
  have hlogpos : (1:ℝ) ≤ 100 * Real.log L := by linarith
  calc X ^ (η/2) / (100 * Real.log L) ≤ X ^ (η/2) := by
        apply div_le_self (le_of_lt hSpos) hlogpos
    _ ≤ (m:ℝ) := hmR
    _ ≤ ((goodSet L).card : ℝ) := Nat.cast_le.mpr hcard
end FactorialHypergraph
