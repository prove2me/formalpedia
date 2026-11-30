-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_weight_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:34.719552+00:00
-- url     : https://prove2.me/submissions/cfde71dd-ae32-4429-8ab6-a5d21ceffa06

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7d.hex_bc.Thm_Auto_aux_reductionGaussianExpansion_weight_split
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    Summable gaussianExpansionWeight := by
  let r : ℝ := Real.rpow 2 (-(1 / 6 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr : |r| < 1 := by simpa [abs_of_pos hrpos] using hrlt
  have hgeom : Summable (fun a : ℕ => r ^ a) :=
    summable_geometric_of_abs_lt_one hr
  have hterm (a : ℕ) : r ^ a = Real.rpow 2 (-((a : ℝ) / 6)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hprod := aux_summable_finTwo_product
    (fun a => pow_nonneg hrpos.le a) (fun a => pow_nonneg hrpos.le a) hgeom hgeom
  convert hprod using 1
  funext m
  rw [hterm (m 0), hterm (m 1), aux_reductionGaussianExpansion_weight_split]
  congr 1 <;> ring_nf
end Auto
