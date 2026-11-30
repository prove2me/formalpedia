-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Diso.GD_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:59.286294+00:00
-- url     : https://prove2.me/submissions/d4d9aae8-9298-48f9-9640-47b3ad88fd4c

import Mathlib
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_10.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_GDSpec
import Theorems.hex_e4.hex_34.Thm_CrystallineSemistableComparison_RL_pd_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
variable {l O}
variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace CrystallineSemistableComparison.Pb.Diso
theorem _root_.solution (T : Thick (smFun X q)) (m : ℕ) (hT : Good (l := l) T m) :
    R.IsPd (Ideal.Quotient.mk (lm (l := l) T m)) (GI (l := l) T) (GD T m hT) :=
  (RL.pd_quot hT.1 (GI (l := l) T) (lm (l := l) T m) hT.2.1 hT.2.2).choose_spec
end CrystallineSemistableComparison.Pb.Diso
