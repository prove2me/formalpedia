-- Prove2me | solution 1 for CrystallineSemistableComparison.cC_toV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:58:07.007137+00:00
-- url     : https://prove2.me/submissions/9ebdbb52-9a42-4f41-b3ca-d5afbca34435

import Mathlib
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi
import Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
import Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R} {C : PerC R} {I : Iso l K C.K₀}
variable {β : BMap G D} {β₁ : BPhi β}
variable (hF : R.Facts) (hC : C.Facts) (Fm : FMap G C I D β₁.pull)
variable (hL : D.Laws G) (E : EMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution {M : Model l K} (hM : G M) (a : D.Ch M) (n : ℕ) (u : M.T n) (f : Module.Dual C.K₀ (I.D M n)) :
    cC hF hC Fm hL E M n (M.toV n u) f = delta hF hC Fm a n (E.e a n u) f := by
  rw [toV_eq, cC_tmV hF hC Fm hL E hM, map_one, one_mul, deltaE_indep hF hC Fm hL E hM]
end CrystallineSemistableComparison
