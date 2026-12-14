-- Prove2me | Definitions.hex_8a.hex_21.Def_DSubmissionMultiscalePlanStageSpectraBits
-- name    : DSubmissionMultiscalePlanStageSpectraBits
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:27:24.924483+00:00
-- url     : https://prove2.me/theorems/8a21f838-2e32-5b01-ad2d-5d614ac22303
-- title:
--   D module Submission.Multiscale.PlanStageSpectraBits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false

/-! # Bit read-back facts for the spectra stage (work item C2, helper)

Word-level facts used by `PlanStageSpectra`:
* `wbit_add_mul`, `wbit_sum`: bits of mixed sums of powers of two;
* `wbit_maskCode`: the mask code of a position set holds its indicator bits (the content of
  `PlannerSpec.maskCode_wbit`, reproved here so that this item does not depend on A2);
* `pack_wbit`, `unpack_val`: `FlatLabelConvolutionRAM.pack` is high-bit-first, so local bit `i`
  of `unpackLocal n x` is bit `n-1-i` of `x`;
* `labelCode_bit`: letter bit `b` at position `p` of a label is bit `off p + b` of its code. -/

namespace Multiscale.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits (wbit)
open AdaptiveDFT AdaptiveDFT.AdaptiveLinearCover
noncomputable section

/-! ## Bits of sums of powers of two -/

theorem wbit_add_mul (q a n j : ℕ) (hq : q < 2 ^ n) :
    wbit (q + 2 ^ n * a) j = if j < n then wbit q j else wbit a (j - n) := by
  unfold wbit
  split_ifs with hj
  · have h1 : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
    rw [h1, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have h2 : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2, mul_assoc, Nat.add_mul_mod_self_left]
  · have h1 : 2 ^ j = 2 ^ n * 2 ^ (j - n) := by rw [← pow_add]; congr 1; omega
    rw [h1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt hq, zero_add]

theorem sum_pow_lt (n : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2) :
    ∑ i ∈ range n, c i * 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := hc n
    have : c n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem wbit_sum (n j : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2) (hj : j < n) :
    wbit (∑ i ∈ range n, c i * 2 ^ i) j = c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, mul_comm (c n), wbit_add_mul _ _ _ _ (sum_pow_lt n c hc)]
    split_ifs with h
    · exact ih h
    · have : j = n := by omega
      subst this
      simp only [Nat.sub_self, wbit, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt (hc j)

/-! ## Mask codes -/

theorem maskCode_eq {L : ℕ} (D : Finset (Fin L)) :
    PlannerSpec.maskCode D =
      ∑ i ∈ range L, (if h : i < L then (if (⟨i, h⟩ : Fin L) ∈ D then 1 else 0) else 0) * 2 ^ i := by
  unfold PlannerSpec.maskCode
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < L then (if (⟨i, h⟩ : Fin L) ∈ D then 1 else 0)
    else 0) * 2 ^ i), ← sum_filter_add_sum_filter_not univ (· ∈ D)]
  have h2 : ∑ x ∈ univ.filter (fun x : Fin L => x ∉ D),
      (if h : x.val < L then (if (⟨x.val, h⟩ : Fin L) ∈ D then 1 else 0) else 0) * 2 ^ x.val = 0 :=
    sum_eq_zero fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      simp [x.isLt, hx]
  rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun x hx => ?_
  simp [x.isLt, hx]

theorem wbit_maskCode {L : ℕ} (D : Finset (Fin L)) (q : Fin L) :
    wbit (PlannerSpec.maskCode D) q.val = if q ∈ D then 1 else 0 := by
  rw [maskCode_eq, wbit_sum _ _ _ (fun i => by split_ifs <;> omega) q.isLt]
  simp [q.isLt]

theorem maskCode_lt' {L : ℕ} (D : Finset (Fin L)) : PlannerSpec.maskCode D < 2 ^ L := by
  rw [maskCode_eq]; exact sum_pow_lt _ _ fun i => by split_ifs <;> omega

theorem mem_iff_wbit {L : ℕ} (D : Finset (Fin L)) (q : Fin L) :
    q ∈ D ↔ wbit (PlannerSpec.maskCode D) q.val = 1 := by
  rw [wbit_maskCode]; split_ifs with h <;> simp [h]

/-! ## The high-bit-first local packing -/

theorem pack_wbit (n : ℕ) (u : Bits (Fin n)) (i : Fin n) :
    wbit (FlatLabelConvolutionRAM.pack n u) (n - 1 - i.val) = (u i).val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hp : FlatLabelConvolutionRAM.pack (n + 1) u =
        FlatLabelConvolutionRAM.pack n (Fin.tail u) + 2 ^ n * (u 0).val := by
      rw [FlatLabelConvolutionRAM.pack]
      have : (u 0) = 0 ∨ (u 0) = 1 := by generalize u 0 = z; revert z; decide
      rcases this with h | h <;> simp [h, add_comm] <;> rfl
    rw [hp, wbit_add_mul _ _ _ _ (FlatLabelConvolutionRAM.pack_lt n _)]
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ := by
        refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
        simp only [Fin.val_succ]
        have : i.val ≠ 0 := by intro h0; rw [h0] at h; omega
        omega
      have := ih (Fin.tail u) j
      simp only [Fin.val_succ] at h ⊢
      rw [show n + 1 - 1 - (j.val + 1) = n - 1 - j.val by omega, this]
      rfl
    · have hi : i = 0 := Fin.ext (by show i.val = 0; omega)
      subst hi
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, wbit, pow_zero,
        Nat.div_one]
      exact Nat.mod_eq_of_lt (ZMod.val_lt _)

theorem pack_inj (n : ℕ) {u v : Bits (Fin n)}
    (h : FlatLabelConvolutionRAM.pack n u = FlatLabelConvolutionRAM.pack n v) : u = v := by
  have := (FlatLabelConvolutionRAM.packEquiv n).injective (a₁ := u) (a₂ := v) (Fin.ext h)
  exact this

theorem pack_unpack (n x : ℕ) (hx : x < 2 ^ n) :
    FlatLabelConvolutionRAM.pack n (Shape.unpackLocal n x) = x := by
  have hex : ∃ b, FlatLabelConvolutionRAM.pack n b = x := by
    obtain ⟨u, hu⟩ := (FlatLabelConvolutionRAM.packEquiv n).surjective ⟨x, hx⟩
    exact ⟨u, congrArg Fin.val hu⟩
  unfold Shape.unpackLocal
  rw [dite_cond_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem unpack_pack (n : ℕ) (u : Bits (Fin n)) :
    Shape.unpackLocal n (FlatLabelConvolutionRAM.pack n u) = u :=
  pack_inj n (pack_unpack n _ (FlatLabelConvolutionRAM.pack_lt n u))

theorem unpack_val (n x : ℕ) (hx : x < 2 ^ n) (i : Fin n) :
    (Shape.unpackLocal n x i).val = wbit x (n - 1 - i.val) := by
  conv_rhs => rw [← pack_unpack n x hx]
  rw [pack_wbit]

/-! ## Label codes -/

theorem bitsOf_val (r j : ℕ) (b : Fin r) : (RAM.bitsOf r j b).val = wbit j b.val := by
  rw [← Binary.bits_div, RAM.bitsOf_loc]
  unfold wbit
  have h1 : 2 ^ r = 2 ^ b.val * 2 ^ (r - b.val) := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ (r - b.val) = 2 * 2 ^ (r - b.val - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, h2, Nat.mod_mul_right_mod]

theorem labelCode_bit (S : Shape) (v : S.Label) (p : Fin S.L) (b : Fin (S.r p)) :
    (v p b).val = wbit (S.labelCode v) (S.off p + b.val) := by
  conv_lhs => rw [← S.labelOf_labelCode v]
  unfold Shape.labelOf
  rw [bitsOf_val]
  unfold wbit
  rw [Nat.div_div_eq_div_mul, ← pow_add]

end
end Multiscale.PlanStageSpectra


