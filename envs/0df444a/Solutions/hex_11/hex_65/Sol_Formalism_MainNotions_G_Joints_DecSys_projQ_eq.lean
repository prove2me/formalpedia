-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.DecSys.projQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:41:09.484813+00:00
-- url     : https://prove2.me/submissions/2c48c7a1-fd74-4895-b0a6-a52ba2b3679f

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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W : I → Submodule K V} {e : I → Module.End K V}
namespace Formalism.MainNotions.G.Joints
namespace DecSys
theorem _root_.solution (h : DecSys W e) (Q : I → Prop) [DecidablePred Q] {x : V} {T : Finset I}
    (hT : x = ∑ mu ∈ T, e mu x) : h.projQ Q x = ∑ mu ∈ T.filter Q, e mu x := by
  have h1 : h.projQ Q x = _ := h.projFun_eq Q hT
  rw [h1]
  congr
end DecSys
end Formalism.MainNotions.G.Joints
