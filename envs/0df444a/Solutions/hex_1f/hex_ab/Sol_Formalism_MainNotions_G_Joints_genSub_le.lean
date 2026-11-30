-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.genSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:26.607167+00:00
-- url     : https://prove2.me/submissions/925dee6f-82fb-4945-bc5c-48650ee28d08

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_91.hex_f6.Thm_Formalism_MainNotions_G_Joints_isoH_umon_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (v : V) (W : Submodule K V) (hW : Stab E W) (hv : v ∈ W) : genSub E v ≤ W := by
  unfold genSub
  rw [Submodule.span_le]
  rintro x ⟨u, hu, rfl⟩
  exact isoH_umon_mem E W hW u hu v hv
end Formalism.MainNotions.G.Joints
