-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.crRes_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:37:20.486514+00:00
-- url     : https://prove2.me/submissions/9265e9a4-cd91-48b8-9d1d-d5b1062504e8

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
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (P : Submodule K V) (hP : Stab E P) (a b : Fin n) (x : P) :
    ((crRes E P hP a b x : P) : V) = E a b (x : V) := rfl
end Formalism.MainNotions.G.Joints
