-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.LawX.inv_natPow_rpow_neg_half_even_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:12.926131+00:00
-- url     : https://prove2.me/submissions/62a1273b-e44b-4002-a244-63fb3788c263

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.LawX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Tls2.Ming3.LawX
theorem _root_.solution {A H : ℝ} (hA : 0 < A) (hH : 0 < H) (N r : ℝ) :
    A ^ (N / 2) * H ^ (-r / 2) * ((H⁻¹) ^ (-r) * A ^ (-N)) = A ^ (-N / 2) * H ^ (r / 2) := by
  rw [Real.inv_rpow hH.le, Real.rpow_neg hH.le, inv_inv]
  have e1 : A ^ (-N / 2) = A ^ (N / 2) * A ^ (-N) := by
    rw [← Real.rpow_add hA]; congr 1; ring
  have e2 : H ^ (r / 2) = H ^ (-r / 2) * H ^ r := by
    rw [← Real.rpow_add hH]; congr 1; ring
  rw [e1, e2]; ring
end PositivityTheory.Tls2.Ming3.LawX
