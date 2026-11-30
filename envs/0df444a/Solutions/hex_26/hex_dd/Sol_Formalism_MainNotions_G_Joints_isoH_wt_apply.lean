-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoH_wt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:28:38.160649+00:00
-- url     : https://prove2.me/submissions/988fd998-fdee-4e84-8984-ace98fee38e0

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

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
theorem _root_.solution (E : GLOps n K V) (mu : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E mu) (a : Fin n) :
    E a a x = (mu a : K) • x := by
  unfold weightSp at hx
  rw [Submodule.mem_iInf] at hx
  have h1 := hx a
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h1
  exact h1
end Formalism.MainNotions.G.Joints
