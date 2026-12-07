-- Prove2me | solution 2 for GlobalTheory.DriftCovolume.finMu_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:56:51.032111+00:00
-- url     : https://prove2.me/submissions/19636732-9c6b-4efc-aa2f-205d8377212c

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuOfCovolume
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsFiniteMeasureCoverUnitaryLatticeStatement
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Theorems.hex_fd.hex_4c.Thm_GlobalTheory_ClosedFiniteMeasure_finMu_of_covolume
import Theorems.hex_bf.hex_d7.Thm_GlobalTheory_T_exists_finite_measure_cover_unitary_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MeasureTheory Topology
open scoped ComplexOrder ENNReal Matrix
open GlobalTheory GlobalTheory.DriftCovolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DriftCovolume
theorem _root_.solution : ∀ (r : ℕ) (X : Data E r), FinMu X :=
  GlobalTheory.ClosedFiniteMeasure.finMu_of_covolume GlobalTheory.T.exists_finite_measure_cover_unitary_lattice
end GlobalTheory.DriftCovolume
