-- Prove2me | solution 1 for GlobalTheory.Cusp.Model.rank_minusHyp_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:31.965502+00:00
-- url     : https://prove2.me/submissions/a7def4ed-9695-4411-aad2-7619785ecf80

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_58.hex_a8.Thm_GlobalTheory_Cusp_rank_minusHyp
import Theorems.hex_aa.hex_ea.Thm_GlobalTheory_Cusp_wittIndex_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]
namespace GlobalTheory.Cusp.Model
theorem _root_.solution (D : D7) : (minusHyp (plane D) 1 (wittIndex_plane D).ge).rank = 0 := by
  have h : _ + 2 * 1 = 2 := rank_minusHyp (wittIndex_plane D).ge
  omega
end GlobalTheory.Cusp.Model
