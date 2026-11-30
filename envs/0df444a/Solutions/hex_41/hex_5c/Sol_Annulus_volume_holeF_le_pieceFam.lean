-- Prove2me | solution 1 for Annulus.volume_holeF_le_pieceFam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:39.15508+00:00
-- url     : https://prove2.me/submissions/9e578d18-d8ca-4fd7-8230-1b572f115059

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_c3.hex_fa.Thm_Annulus_volume_extra_le
public import Theorems.hex_2e.hex_ed.Thm_Annulus_holeF_subset_pieceFam

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    volume (holeF P) ≤ volume (holeF (pieceFam P hw)) +
      ENNReal.ofReal (Fintype.card ι * (2 * w)) := by
  refine (measure_mono (holeF_subset_pieceFam P hw)).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i, volume ((enlarged (P i) w \ (P i).carrier) ∩ unitDisk)
      ≤ ∑ _i : ι, ENNReal.ofReal (2 * w) := Finset.sum_le_sum fun i _ => volume_extra_le _ hw
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
end Annulus
