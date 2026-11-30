-- Prove2me | solution 1 for GlobalTheory.PullSharp.both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:17:17.233769+00:00
-- url     : https://prove2.me/submissions/8caa7842-3dac-4a3b-a72a-58327abb1168

import Mathlib
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_GtBaseChangeSharp
import Theorems.hex_25.hex_b3.Thm_GlobalTheory_laws3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullSharp
namespace GlobalTheory.PullSharp
theorem _root_.solution : GtBaseChangeSt ∧ CubePullSt := ⟨GlobalTheory.laws3.1, GlobalTheory.laws3.2⟩
end GlobalTheory.PullSharp
