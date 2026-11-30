-- Prove2me | solution 1 for RamanujanNested.targetRadical_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:03.571377+00:00
-- url     : https://prove2.me/submissions/7ad96e3e-f6e6-4ac0-8c84-f7ecdc32c61f

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Theorems.hex_2b.hex_58.Thm_RamanujanNested_targetCoeff_nonneg
public import Theorems.hex_07.hex_f6.Thm_RamanujanNested_targetRadical_bounded
public import Theorems.hex_f0.hex_b3.Thm_RamanujanNested_targetRadical_gap_geometric
public import Theorems.hex_c1.hex_9f.Thm_RamanujanNested_targetCoeff_ratio_lt_one

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) :
    Filter.Tendsto (fun d => rollUp (fun _ => targetCoeff t) T d) Filter.atTop (nhds t) := by
  have hratio_nonneg : 0 ≤ targetCoeff t / t :=
    div_nonneg (targetCoeff_nonneg ht) (le_trans zero_le_one ht)
  have hratio_lt1 : targetCoeff t / t < 1 := targetCoeff_ratio_lt_one ht
  have hgeom : Filter.Tendsto (fun d : ℕ => (targetCoeff t / t) ^ d * (t - T))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun d : ℕ => (targetCoeff t / t) ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
    simpa using h0.mul_const (t - T)
  have hbound := targetRadical_gap_geometric ht hT0 hTt
  have hlo : ∀ d, (0:ℝ) ≤ t - rollUp (fun _ => targetCoeff t) T d := fun d => by
    have := (targetRadical_bounded ht hT0 hTt d).2
    linarith
  have hsqueeze : Filter.Tendsto (fun d => t - rollUp (fun _ => targetCoeff t) T d)
      Filter.atTop (nhds 0) :=
    squeeze_zero hlo hbound hgeom
  have := hsqueeze.const_sub t
  simpa using this
end RamanujanNested
