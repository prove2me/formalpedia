-- Prove2me | Definitions.hex_61.hex_08.Def_DSubmissionCubeCountingBank
-- name    : DSubmissionCubeCountingBank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:00:57.167198+00:00
-- url     : https://prove2.me/theorems/61085a3e-43aa-5eb8-b9d7-98c2999ee277
-- title:
--   D module Submission.Cube.CountingBank
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_70.hex_84.Def_DSubmissionCubeBankBill
import Definitions.hex_08.hex_9e.Def_DSubmissionCubeCountingWork
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_15.hex_1a.Def_DSubmissionMultiscaleInputsWeight

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The three counting fields of `Cube.TopLevel.Inputs` for `Cube.BankBill`

For the committed bank bill (`BankBill.bankCalls`, `BankBill.bankOrd`):
* `width_le`  with `widthConst = 2`;
* `weight_le` with `weightConst = 10` (the sentinels, appended once, cost
  `(2 + 2·nKeys)/(W 2^m) ≤ 4 P^(2d) 2^β` on top of the constant-9 bound of the stage lists);
* `bank_work_le` with `bankK = 132·3000 + 124·10^6`, `bankC = 10`.

These are the arguments of `Cube.BankInst.mkBankFields`. -/

namespace Cube.Counting
open Finset Filter Multiscale
open AdaptiveDFT.AdaptiveRootFreeDriver (scale)
open Multiscale.InputsWeight (wsum gam wsum_append wsum_nonneg wsum_le_length)
open Cube.WidthPlan (shape banks)
noncomputable section

theorem nOut_bb (m : ℕ) : BankBill.nOut m = nOut m := rfl
theorem nIn_bb (m : ℕ) : BankBill.nIn m = nIn m := rfl
theorem nEv_bb (m : ℕ) : BankBill.nEv m = nEv m := rfl

theorem bankCalls_bb (k : ℕ) : BankBill.bankCalls k =
    Design.bankCalls (nOut (WidthPlan.m k)) (nEv (WidthPlan.m k)) (nIn (WidthPlan.m k))
      (srcC k) (edgeC k) (dstC k) ++ sentC k := rfl

/-! ## Width -/

/-- **`Inputs.width_le`** for `BankBill.bankCalls`, `widthConst = 2`. -/
theorem bb_width_le : ∀ᶠ k : ℕ in atTop,
    ∀ u ∈ BankBill.bankCalls k, u ≤ 2 * Policy.Q k * WidthPlan.f k :=
  Eventually.of_forall fun k u hu => width_le_gen k _ _ _ u (by rw [← bankCalls_bb]; exact hu)

/-! ## Weight -/

theorem sent_widths_low (k : ℕ) : ∀ u ∈ sentC k, u ≤ WidthPlan.low k := by
  intro u hu
  refine (sentinel_widths_le _ _ u hu).trans ?_
  unfold WidthPlan.low
  have hm := WidthPlan.m_pos k
  have : 2 * ((shape k).auxDim + 1) ≤ 2 * (WidthPlan.m k + WidthPlan.a k) := by
    unfold WidthPlan.a; omega
  calc WidthPlan.f k * (2 * ((shape k).auxDim + 1)) ≤ WidthPlan.f k * (2 * (WidthPlan.m k + WidthPlan.a k)) :=
        Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem sentC_length (k : ℕ) : (sentC k).length = 2 + 2 * NK k := by
  unfold sentC Shape.sentinelCallbacks NK
  simp only [List.length_cons, List.length_flatMap, List.length_nil]
  induction ((shape k).keyList (banks k)) with
  | nil => simp
  | cons σ l ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- The sentinels, priced once: `groups · wsum ≤ (2 + 2 nKeys)/W`. -/
theorem sent_norm (k : ℕ) (hf : 0 < WidthPlan.f k) :
    (WidthPlan.groups k : ℝ) * wsum k (sentC k) ≤ (2 + 2 * (NK k : ℝ)) / WidthPlan.W k := by
  have h := wsum_le_length k (WidthPlan.low k) (sentC k) (sent_widths_low k) (WidthPlan.low_le_k k)
  rw [sentC_length] at h
  have hg := groups_gam k hf
  have hV : ((Vk k : ℕ) : ℝ) = (2 : ℝ) ^ WidthPlan.low k := by rw [Vk_eq]; push_cast; rfl
  have e1 : (2 : ℝ) ^ WidthPlan.low k / 2 ^ k = gam k (Vk k) * Real.sqrt ((k : ℝ) + 1) := by
    unfold gam; rw [hV]
    have : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  rw [e1] at h
  have hG0 : (0 : ℝ) ≤ WidthPlan.groups k := Nat.cast_nonneg _
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hW0 : (0 : ℝ) < WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ WidthPlan.m k := one_le_pow₀ (by norm_num)
  calc (WidthPlan.groups k : ℝ) * wsum k (sentC k)
      ≤ (WidthPlan.groups k : ℝ) * (((2 + 2 * NK k : ℕ) : ℝ) * (gam k (Vk k) * Real.sqrt ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h hG0
    _ = ((2 + 2 * NK k : ℕ) : ℝ) * ((WidthPlan.groups k : ℝ) * gam k (Vk k)) * Real.sqrt ((k : ℝ) + 1) := by ring
    _ = ((2 + 2 * NK k : ℕ) : ℝ) / ((WidthPlan.W k : ℝ) * (2 : ℝ) ^ WidthPlan.m k) := by
        rw [hg]; field_simp
    _ ≤ ((2 + 2 * NK k : ℕ) : ℝ) / (WidthPlan.W k : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hW0
        nlinarith
    _ = _ := by push_cast; ring

/-- **`Inputs.weight_le`** for `BankBill.bankCalls`, `weightConst = 10`. -/
theorem bb_weight_le : ∀ᶠ k : ℕ in atTop,
    (WidthPlan.groups k : ℝ) * ((BankBill.bankCalls k).map fun u => scale u / scale k).sum ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (10 * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k := by
  filter_upwards [weight_le, WidthPlan.eventually_f_pos] with k h9 hf
  change (WidthPlan.groups k : ℝ) * wsum k (bankCalls k) ≤ _ at h9
  change (WidthPlan.groups k : ℝ) * wsum k (BankBill.bankCalls k) ≤ _
  rw [bankCalls_bb, wsum_append]
  change (WidthPlan.groups k : ℝ) * (wsum k (bankCalls k) + wsum k (sentC k)) ≤ _
  have hs := sent_norm k hf
  set P : ℝ := ((Policy.poly k : ℕ) : ℝ)
  have hP := poly_ge k
  have hP1 : (1 : ℝ) ≤ P := by linarith
  set B2 : ℝ := (2 : ℝ) ^ Policy.beta k
  have hB : (1 : ℝ) ≤ B2 := one_le_pow₀ (by norm_num)
  have hW0 : (0 : ℝ) < WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  have hW1 : (1 : ℝ) ≤ WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  have hNK : (NK k : ℝ) ≤ WidthPlan.W k * P ^ (2 * Policy.d k) * B2 := by
    have h1 := FV_real k
    have h2 : NK k ≤ CountingLabels.FV k := NK_le_FV k
    have : (NK k : ℝ) ≤ CountingLabels.FV k := by exact_mod_cast h2
    linarith
  have hS : (2 + 2 * (NK k : ℝ)) / WidthPlan.W k ≤ 4 * P ^ (2 * Policy.d k) * B2 := by
    rw [div_le_iff₀ hW0]
    have h1 : (1 : ℝ) ≤ P ^ (2 * Policy.d k) := one_le_pow₀ hP1
    have h2 : (1 : ℝ) ≤ WidthPlan.W k * P ^ (2 * Policy.d k) := one_le_mul_of_one_le_of_one_le hW1 h1
    have h3 : (1 : ℝ) ≤ WidthPlan.W k * P ^ (2 * Policy.d k) * B2 := one_le_mul_of_one_le_of_one_le h2 hB
    have h4 : 4 * P ^ (2 * Policy.d k) * B2 * WidthPlan.W k = 4 * (WidthPlan.W k * P ^ (2 * Policy.d k) * B2) := by
      ring
    rw [h4]; linarith
  have hA : P ^ (2 * Policy.d k) * P ≤ P ^ (9 * (Policy.d k + 1)) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hP1 (by omega)
  have hC : P * P ^ (9 * (Policy.d k + 1)) ≤ P ^ (10 * (Policy.d k + 1)) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hP1 (by omega)
  have hX0 : (0 : ℝ) ≤ P ^ (9 * (Policy.d k + 1)) := by positivity
  have hY0 : (0 : ℝ) ≤ P ^ (2 * Policy.d k) := by positivity
  have hfinal : P ^ (9 * (Policy.d k + 1)) + 4 * P ^ (2 * Policy.d k) ≤ P ^ (10 * (Policy.d k + 1)) := by
    nlinarith
  calc (WidthPlan.groups k : ℝ) * (wsum k (bankCalls k) + wsum k (sentC k))
      = (WidthPlan.groups k : ℝ) * wsum k (bankCalls k) + (WidthPlan.groups k : ℝ) * wsum k (sentC k) := by ring
    _ ≤ P ^ (9 * (Policy.d k + 1)) * B2 + 4 * P ^ (2 * Policy.d k) * B2 := add_le_add h9 (hs.trans hS)
    _ = (P ^ (9 * (Policy.d k + 1)) + 4 * P ^ (2 * Policy.d k)) * B2 := by ring
    _ ≤ P ^ (10 * (Policy.d k + 1)) * B2 := mul_le_mul_of_nonneg_right hfinal (by positivity)

/-! ## Work -/

theorem bankWork_le (k : ℕ) :
    BankRAM.bankWork (WidthPlan.W k) (2 ^ WidthPlan.m k) (2 ^ WidthPlan.low k) (WidthPlan.e k) 11 11 + 24 ≤
      3000 * ((WidthPlan.W k + 1) * (2 ^ WidthPlan.m k + 1) * (Vk k + 1)) := by
  rw [← Vk_eq]
  have he : WidthPlan.e k ≤ Vk k := by
    have h1 : WidthPlan.e k ≤ WidthPlan.f k * (2 * (WidthPlan.m k + WidthPlan.a k)) := by
      unfold WidthPlan.e; nlinarith
    exact h1.trans (Nat.lt_two_pow_self).le
  unfold BankRAM.bankWork
  generalize WidthPlan.W k = W at *
  generalize 2 ^ WidthPlan.m k = n at *
  generalize Vk k = V at *
  generalize WidthPlan.e k = e at *
  have h1 : (n + 1) * (W + 1) ≤ (W + 1) * (n + 1) * (V + 1) := by
    rw [Nat.mul_comm (n + 1)]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : n * ((W + 1) * (V + 1)) ≤ (W + 1) * (n + 1) * (V + 1) := by
    calc n * ((W + 1) * (V + 1)) ≤ (n + 1) * ((W + 1) * (V + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h3 : V + 1 ≤ (W + 1) * (n + 1) * (V + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : n + 1 ≤ (W + 1) * (n + 1) * (V + 1) :=
    (Nat.le_mul_of_pos_left (n + 1) (show 0 < W + 1 by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h5 : 1 ≤ (W + 1) * (n + 1) * (V + 1) := by omega
  have q1 : 250 * (W + 1) * (n + 1) * (V + 1) = 250 * ((W + 1) * (n + 1) * (V + 1)) := by ring
  have q2 : 50 * (n + 1) * (W + 1) = 50 * ((n + 1) * (W + 1)) := by ring
  have q3 : 50 * (W + 1) * (n + 1) = 50 * ((n + 1) * (W + 1)) := by ring
  have q4 : n * (500 * (W + 1) * (V + 1) + 60) = 500 * (n * ((W + 1) * (V + 1))) + 60 * n := by ring
  have q5 : (n + 1) * (11 + 11 + 20) = 42 * (n + 1) := by ring
  rw [q1, q2, q3, q4, q5]
  generalize (W + 1) * (n + 1) * (V + 1) = X at *
  generalize (n + 1) * (W + 1) = Y at *
  generalize n * ((W + 1) * (V + 1)) = Z at *
  omega

/-- **`Inputs.bank_work_le`** for `BankBill.bankOrd`, `bankK = 132·3000 + 124·10^6`, `bankC = 10`. -/
theorem bb_bank_work_le : ∀ᶠ k : ℕ in atTop,
    ((WidthPlan.groups k * BankBill.bankOrd k : ℕ) : ℝ) ≤
      TopLevel.ordinaryForm (132 * 3000 + 124000000) 10 k := by
  refine bank_work_le_gen BankBill.bankOrd (fun k => nOut (WidthPlan.m k)) (fun k => nEv (WidthPlan.m k))
    (fun k => nIn (WidthPlan.m k)) 3000
    (Eventually.of_forall fun k => nOut_add_nIn_le' _ (WidthPlan.m_pos k))
    (Eventually.of_forall fun k => nEv_le _) ?_
  filter_upwards [WidthPlan.eventually_f_pos] with k hf
  rw [BankBill.bankOrd_eq]
  have hB := bankWork_le k
  have hA : BankBill.nAdd (WidthPlan.m k) * BankBill.addW k ≤ nEv (WidthPlan.m k) * addW k :=
    Nat.mul_le_mul_right _ (BankBill.nAdd_le _)
  have ep : BankBill.prepW k = prepW k := rfl
  have em : BankBill.mixW k = mixW k := rfl
  have ef : BankBill.finW k = finW k := rfl
  rw [ep, em, ef, nOut_bb, nIn_bb, nEv_bb]
  set n := 2 ^ WidthPlan.m k
  set E := nEv (WidthPlan.m k)
  have e1 : E * (mixW k + addW k + 3000 * (n + 1)) =
      E * (mixW k + 100 * (n + 1) + 1000) + E * addW k + E * (2900 * n + 1900) := by ring
  have e2 : nOut (WidthPlan.m k) * (prepW k + 3000 * (n + 1)) ≥
      nOut (WidthPlan.m k) * (prepW k + 100 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
  have e3 : nIn (WidthPlan.m k) * (finW k + 3000 * (n + 1)) ≥
      nIn (WidthPlan.m k) * (finW k + 100 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
  have e4 : E ≤ E * (2900 * n + 1900) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end
end Cube.Counting


