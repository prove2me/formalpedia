-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.normalizedMeasure_probability
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:20.788192+00:00
-- url     : https://prove2.me/submissions/0fb65654-2d96-43bd-8011-de4d2db27f68

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_a5.hex_48.Thm_CVQKD_Operator_normalizedMeasure_probability_of_mass
import Theorems.hex_88.hex_b0.Thm_CVQKD_Operator_truncatedMeasure_univ

noncomputable section

/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

theorem solution (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) : IsProbabilityMeasure (normalizedMeasure n η) :=
  normalizedMeasure_probability_of_mass n hn hη0 hη1 (truncatedMeasure_univ hn hη0.le hη1)
