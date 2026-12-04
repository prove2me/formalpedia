-- Prove2me | solution 1 for PiPower.extendedExponent_eq_one_add_orbit_limsup
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:41.292567+00:00
-- url     : https://prove2.me/submissions/5f431b57-701a-4a6e-ba37-0c819638ed09

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology

namespace PiPower



theorem nearestIntegerDistance_le (x : ℝ) (p : ℤ) :
    nearestIntegerDistance x ≤ |x - (p : ℝ)| :=
  round_le x p







/-- At a positive height, taking the nearest numerator converts the approximation
inequality exactly into a threshold on the normalized orbit logarithm. -/
private theorem approximation_iff {x : ℝ} (hx : Irrational x) (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : 0 < n) (v : ℝ) :
    (∃ p : ℤ, |x - (p : ℝ) / (b ^ n : ℕ)| ≤ ((b ^ n : ℕ) : ℝ) ^ (-v)) ↔
    v - 1 ≤ - Real.log (nearestIntegerDistance ((b : ℝ)^n * x)) / ((n : ℝ) * Real.log b) := by
  let q : ℝ := (b:ℝ)^n
  have hb' : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq : 0 < q := pow_pos (zero_lt_one.trans hb') _
  have hscale (p : ℤ) : |q*x - (p:ℝ)| = |x - (p:ℝ)/q| * q := by
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
    congr 1
    field_simp
  have hx' : Irrational (q*x) := by
    have := (irrational_natCast_mul_iff (n:=b^n) (x:=x)).2 ⟨by positivity, hx⟩
    simpa [q] using this
  let y := nearestIntegerDistance (q*x)
  have hy : 0 < y := abs_pos.mpr (sub_ne_zero.mpr (hx'.ne_int _))
  have hd : 0 < (n:ℝ)*Real.log b := mul_pos (by exact_mod_cast hn) (Real.log_pos hb')
  have hp : q ^ (-v) * q = q ^ (1-v) := by
    conv_lhs => rhs; rw [← Real.rpow_one q]
    rw [← Real.rpow_add hq]
    congr 1; ring
  push_cast
  change (∃ p : ℤ, |x - (p:ℝ)/q| ≤ q ^ (-v)) ↔ v-1 ≤ -Real.log y / _
  have hm : (∃ p : ℤ, |x - (p:ℝ)/q| ≤ q ^ (-v)) ↔ y ≤ q^(1-v) := by
    rw [← hp]
    constructor
    · rintro ⟨p,hp'⟩
      exact (nearestIntegerDistance_le _ p).trans <| (hscale p).le.trans <| mul_le_mul_of_nonneg_right hp' hq.le
    · intro h
      exact ⟨round (q*x), (le_of_mul_le_mul_right (by
        rw [← hscale]; exact h) hq)⟩
  rw [hm, ← Real.log_le_log_iff hy (Real.rpow_pos_of_pos hq _), Real.log_rpow hq, le_div_iff₀ hd]
  have hlog : Real.log q = n * Real.log b := Real.log_pow ..
  rw [hlog]
  constructor <;> intro h <;> linarith only [h]









end PiPower
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {x : ℝ} (hx : Irrational x)
    (b : ℕ) (hb : 2 ≤ b) :
    extendedExponent b x =
    1 + limsup (fun n : ℕ => ((-Real.log (nearestIntegerDistance ((b:ℝ)^n*x)) /
      ((n:ℝ)*Real.log b) : ℝ) : EReal)) atTop := by
  let f (n : ℕ) : ℝ := -Real.log (nearestIntegerDistance ((b:ℝ)^n*x)) / ((n:ℝ)*Real.log b)
  let L := limsup (fun n => (f n : EReal)) atTop
  have ha (v : ℝ) : v ∈ PiNormality.RestrictedExponent.approximationExponents b x ↔
      ∃ᶠ n : ℕ in atTop, ((v-1 : ℝ) : EReal) ≤ (f n : EReal) := by
    apply Filter.frequently_congr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [EReal.coe_le_coe_iff]
    exact approximation_iff hx b hb n hn v
  have hadd (v : ℝ) : (1 : EReal) + ((v-1 : ℝ) : EReal) = (v : EReal) := by
    rw [← EReal.coe_one, ← EReal.coe_add]
    congr 1; ring
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v,hv,rfl⟩
    change (v:EReal) ≤ 1 + L
    rw [← hadd v]
    exact add_le_add (le_refl (1:EReal)) (le_limsup_of_frequently_le ((ha v).mp hv))
  · by_contra! h
    obtain ⟨r,hr₁,hr₂⟩ := EReal.exists_rat_btwn_of_lt h
    have hr : (((r:ℝ)-1 : ℝ) : EReal) < L := by
      by_contra! hn
      have h' := add_le_add (le_refl (1:EReal)) hn
      rw [hadd] at h'
      exact hr₂.not_ge h'
    have hf : ∃ᶠ n : ℕ in atTop, ((((r:ℝ)-1 : ℝ) : EReal) ≤ (f n : EReal)) :=
      (frequently_lt_of_lt_limsup (h := hr)).mono (fun _ h' => h'.le)
    exact hr₁.not_ge (le_sSup ⟨(r:ℝ), (ha _).mpr hf,rfl⟩)
