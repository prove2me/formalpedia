-- Prove2me | solution 1 for Annulus.volume_finalHole_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:01.74054+00:00
-- url     : https://prove2.me/submissions/c39a3956-28e3-45fa-abbe-b77ea3b6387b

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Theorems.hex_f4.hex_86.Thm_Annulus_volume_carrier_inter_unitDisk_le
public import Theorems.hex_f1.hex_4a.Thm_Annulus_card_removedSet_le
public import Theorems.hex_86.hex_64.Thm_Annulus_finalHole_subset

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 ≤ w) (hw : EqualWidth P w)
    (pairs : Finset (ι × ι)) :
    volume (finalHole P pairs) ≤ volume (holeF P) + ENNReal.ofReal (4 * w * pairs.card) := by
  refine (measure_mono (finalHole_subset P pairs)).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ k ∈ removedSet pairs, volume ((P k).carrier ∩ unitDisk)
      ≤ ∑ _k ∈ removedSet pairs, ENNReal.ofReal (2 * w) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← hw k]; exact volume_carrier_inter_unitDisk_le _
    _ = ENNReal.ofReal ((removedSet pairs).card * (2 * w)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 * w * pairs.card) := by
        apply ENNReal.ofReal_le_ofReal
        have := card_removedSet_le pairs
        have h' : ((removedSet pairs).card : ℝ) ≤ 2 * pairs.card := by exact_mod_cast this
        nlinarith
end Annulus
