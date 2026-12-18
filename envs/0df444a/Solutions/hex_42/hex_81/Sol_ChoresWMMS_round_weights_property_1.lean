-- Prove2me | solution 1 for ChoresWMMS.round_weights_property_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:56:09.400045+00:00
-- url     : https://prove2.me/submissions/778200e7-d977-4ebc-8355-023c50817910

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

namespace RWT

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]


/-- Rounding up to a power-of-`1/2` multiple of `W`: `x ≤ W/2^p < 2x`. -/
theorem roundW_bounds (W x : ℝ) (hW : 0 < W) (hx : 0 < x) :
    x ≤ W / 2 ^ ⌊Real.logb (1 / 2) (x / W)⌋ ∧ W / 2 ^ ⌊Real.logb (1 / 2) (x / W)⌋ < 2 * x := by
  set y := x / W with hy
  have hy0 : 0 < y := div_pos hx hW
  set L := Real.logb (1 / 2) y
  set p := ⌊L⌋
  have hL : (2 : ℝ) ^ L = y⁻¹ := by
    have h1 : ((1 : ℝ) / 2) ^ L = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
    rw [one_div, Real.inv_rpow (by norm_num)] at h1
    rw [← h1, inv_inv]
  have hp : (2 : ℝ) ^ p = (2 : ℝ) ^ (p : ℝ) := (Real.rpow_intCast 2 p).symm
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hle : (2 : ℝ) ^ (p : ℝ) ≤ 2 ^ L :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le L)
  have hlt : (2 : ℝ) ^ L < 2 ^ ((p : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one L)
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at hlt
  rw [← hp, hL] at hle
  rw [← hp, hL] at hlt
  have hyW : y⁻¹ = W / x := by rw [hy, inv_div]
  rw [hyW] at hle hlt
  constructor
  · rw [le_div_iff₀ h2p]
    rw [le_div_iff₀ hx] at hle
    linarith
  · rw [div_lt_iff₀ h2p]
    rw [div_lt_iff₀ hx] at hlt
    linarith


theorem wmax_ge (I : Instance N M) (j : N) : I.w j ≤ wmax I :=
  Finset.le_sup' I.w (Finset.mem_univ j)

end RWT
end ChoresWMMS

open ChoresWMMS ChoresWMMS.RWT Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    (roundWeights I).Valid ∧ (roundWeights I).v = I.v ∧
    (∀ i, I.w i = wmax I → (roundWeights I).w i = wmax I) ∧
    ∀ i, (∃ p : ℕ, (roundWeights I).w i = wmax I / 2 ^ p) ∧
      I.w i ≤ (roundWeights I).w i ∧ (roundWeights I).w i < 2 * I.w i := by
  have hW : 0 < wmax I := by
    obtain ⟨j⟩ := ‹Nonempty N›
    exact lt_of_lt_of_le (hI.1 j) (wmax_ge I j)
  have hb := fun i => roundW_bounds (wmax I) (I.w i) hW (hI.1 i)
  refine ⟨⟨fun i => lt_of_lt_of_le (hI.1 i) (hb i).1, hI.2⟩, rfl, ?_, ?_⟩
  · intro i hi
    show wmax I / (2 : ℝ) ^ ⌊Real.logb (1 / 2) (I.w i / wmax I)⌋ = wmax I
    rw [hi, div_self hW.ne']; simp
  · intro i
    refine ⟨?_, (hb i).1, (hb i).2⟩
    have hy0 : 0 < I.w i / wmax I := div_pos (hI.1 i) hW
    have hy1 : I.w i / wmax I ≤ 1 := (div_le_one hW).mpr (wmax_ge I i)
    have hL : 0 ≤ Real.logb (1 / 2) (I.w i / wmax I) :=
      Real.logb_nonneg_of_base_lt_one (by norm_num) (by norm_num) hy0 hy1
    have hp : 0 ≤ ⌊Real.logb (1 / 2) (I.w i / wmax I)⌋ := Int.floor_nonneg.mpr hL
    refine ⟨(⌊Real.logb (1 / 2) (I.w i / wmax I)⌋).toNat, ?_⟩
    show wmax I / (2 : ℝ) ^ ⌊Real.logb (1 / 2) (I.w i / wmax I)⌋ = _
    rw [← zpow_natCast, Int.toNat_of_nonneg hp]
