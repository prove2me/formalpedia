-- Prove2me | solution 1 for CVQKD.Operator.truncatedOperator_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:15.867462+00:00
-- url     : https://prove2.me/submissions/79ff1044-fe3c-49b9-a4d4-191570fdacbf

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_b0.hex_44.Thm_CVQKD_Operator_diagonal_rankOne_integral
import Theorems.hex_f1.hex_00.Thm_CVQKD_Operator_integrable_coherentRankOne
import Mathlib.Data.Finsupp.Encodable

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1)
    (u : PhysicalSpace n) :
    (inner ℂ u (truncatedOperator n η u)).re =
      ∫ A, ‖inner ℂ u (normalizedCoherent n A)‖ ^ 2 ∂truncatedMeasure n η :=
  diagonal_rankOne_integral (integrable_coherentRankOne n hn hη) u
