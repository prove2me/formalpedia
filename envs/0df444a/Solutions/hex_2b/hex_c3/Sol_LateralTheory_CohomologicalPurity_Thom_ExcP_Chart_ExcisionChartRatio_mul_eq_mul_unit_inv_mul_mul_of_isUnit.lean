-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.mul_eq_mul_unit_inv_mul_mul_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:16.096574+00:00
-- url     : https://prove2.me/submissions/74264051-a7ac-402d-802f-dc3586ef14e0

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {S : Type} [CommRing S] (p q c : S) (hq : IsUnit q) : p * c = p * ↑hq.unit⁻¹ * (q * c) := by
  rw [mul_assoc, ← mul_assoc _ q, IsUnit.val_inv_mul, one_mul]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
