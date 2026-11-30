-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:17:18.191546+00:00
-- url     : https://prove2.me/submissions/64b32df0-f369-4695-927e-05982cf5061d

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {G : Type*} [Group G] (θ : Monoid.End G) (a b d : G) :
    twConj θ (a * b) d = twConj θ b (twConj θ a d) := by
  simp only [twConj, map_mul]
  group
end GlobalTheory.CompanionTheory.UnitFL
