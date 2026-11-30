-- Prove2me | solution 1 for HsVirial.hardSphereNBCRegion_real_volume_le_forkFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:15.219163+00:00
-- url     : https://prove2.me/submissions/88fa93e3-311e-47d7-a693-5a9caddfde4f

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_2c.hex_c7.Thm_HsVirial_hardSphereForkPackingComplementCard_eq
import Theorems.hex_4d.hex_c1.Thm_HsVirial_hardSphere_nbc_region_real_volume_le_of_forkPacking
import Theorems.hex_0c.hex_0b.Thm_HsVirial_hardSphereForkPacking_two_mul_card_le_pred
import Theorems.hex_88.hex_9b.Thm_HsVirial_hardSphereSeparatedPairRegion_real_volume_ratio
import Theorems.hex_46.hex_68.Thm_HsVirial_hardSphere_exists_forkPacking_card_eq_nu


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      (17 / 32 : ℝ) ^ hardSphereNu T * hardSphereKappa ^ (k - 1) := by
  obtain ⟨P, hP, hcard⟩ := hardSphere_exists_forkPacking_card_eq_nu T
  have hbound := hardSphere_nbc_region_real_volume_le_of_forkPacking hT hP
  rw [hardSphereSeparatedPairRegion_real_volume_ratio,
    hardSphereForkPackingComplementCard_eq hP] at hbound
  have htwo := hardSphereForkPacking_two_mul_card_le_pred hP
  have hpow : 2 * P.card + ((k - 1) - P.card * 2) = k - 1 := by
    omega
  calc
    (volume : Measure (HardSphereConfiguration k 3)).real
          (nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := 3)) T) ≤
        ((17 / 32 : ℝ) * hardSphereKappa ^ 2) ^ P.card *
          hardSphereKappa ^ ((k - 1) - P.card * 2) := hbound
    _ = (17 / 32 : ℝ) ^ P.card *
          (hardSphereKappa ^ 2) ^ P.card *
          hardSphereKappa ^ ((k - 1) - P.card * 2) := by
      rw [mul_pow]
    _ = (17 / 32 : ℝ) ^ P.card *
          hardSphereKappa ^ (2 * P.card) *
          hardSphereKappa ^ ((k - 1) - P.card * 2) := by
      rw [pow_mul]
    _ = (17 / 32 : ℝ) ^ P.card *
          hardSphereKappa ^ (2 * P.card + ((k - 1) - P.card * 2)) := by
      rw [mul_assoc, ← pow_add]
    _ = (17 / 32 : ℝ) ^ P.card * hardSphereKappa ^ (k - 1) := by
      rw [hpow]
    _ = (17 / 32 : ℝ) ^ hardSphereNu T * hardSphereKappa ^ (k - 1) := by
      rw [← hcard]
end HsVirial
