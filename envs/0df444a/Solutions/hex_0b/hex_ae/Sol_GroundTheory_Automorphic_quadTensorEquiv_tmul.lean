-- Prove2me | solution 1 for GroundTheory.Automorphic.quadTensorEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:56.196208+00:00
-- url     : https://prove2.me/submissions/bb086b96-3c38-43b8-9875-df12bc208954

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
variable {L : Type*} [Field L] (d : L) (R : Type*) [CommRing R] [Algebra L R]
namespace GroundTheory.Automorphic
theorem _root_.solution (r : R) (z : QuadraticAlgebra L d 0) :
    quadTensorEquiv d R (r ⊗ₜ z) = ⟨r * algebraMap L R z.re, r * algebraMap L R z.im⟩ :=
  quadTensorHom_tmul d R r z
end GroundTheory.Automorphic
