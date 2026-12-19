-- Prove2me | solution 1 for CVQKD.Resolution.integral_sectorMatrixElement_eq_weightedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:56.140586+00:00
-- url     : https://prove2.me/submissions/001121b0-4d3f-4b2e-9dd2-5f35d0ad6473

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_e5.hex_c5.Thm_CVQKD_Resolution_integral_sectorMatrixElement_eq_weighted
import Theorems.hex_5d.hex_e1.Thm_CVQKD_Resolution_integral_weightedMeasure

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
      ∫ A, rawSectorMatrixElement n k l u v A ∂weightedMeasure n := by
  rw [integral_sectorMatrixElement_eq_weighted hn, integral_weightedMeasure hn]
  rfl
