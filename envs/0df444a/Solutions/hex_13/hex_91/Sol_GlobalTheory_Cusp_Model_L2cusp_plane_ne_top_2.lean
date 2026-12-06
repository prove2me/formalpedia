-- Prove2me | solution 2 for GlobalTheory.Cusp.Model.L2cusp_plane_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:00.192315+00:00
-- url     : https://prove2.me/submissions/388688cd-2ab2-4dc3-949a-25f553cd5ad4

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_d1.hex_41.Thm_GlobalTheory_Cusp_Model_constant_one_not_cuspidal_of_isotropic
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
theorem _root_.solution (μ : Measure (GA D (plane D))) [μ.IsHaarMeasure] : L2cusp (plane D) μ ≠ ⊤ := fun h =>
  constant_one_not_cuspidal_of_isotropic μ (by rw [wittIndex_plane]; exact one_pos) (h ▸ Submodule.mem_top)
end GlobalTheory.Cusp.Model
