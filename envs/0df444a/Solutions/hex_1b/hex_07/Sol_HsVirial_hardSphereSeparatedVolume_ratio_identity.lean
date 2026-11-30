-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedVolume_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:26.441784+00:00
-- url     : https://prove2.me/submissions/dffef297-f70c-4912-9d6d-3eb4a2264577

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Theorems.hex_bd.hex_88.Thm_HsVirial_hardSphereKappa_eq


set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (17 / 32 : ℝ) * hardSphereKappa ^ 2 =
      17 * Real.pi ^ 2 / 18 := by
  rw [hardSphereKappa_eq]
  ring
end HsVirial
