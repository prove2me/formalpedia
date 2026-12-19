-- Prove2me | solution 1 for CVQKD.Resolution.isBounded_matrixBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:28.209254+00:00
-- url     : https://prove2.me/submissions/78b8451a-6a49-49a0-97ee-8480fce8df6e

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock
open scoped CVQKD.Resolution

theorem solution : Bornology.IsBounded matrixBall :=
  Metric.isBounded_closedBall.subset matrixBall_subset_closedBall
