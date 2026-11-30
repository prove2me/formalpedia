-- Prove2me | solution 1 for GlobalTheory.GroupAlg.center_mem_span_classSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:55.0528+00:00
-- url     : https://prove2.me/submissions/bcb60b33-2afa-464d-8cc9-3c2262c2ad1b

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_GroupAlg_ClassSum_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.GroupAlg
theorem _root_.solution : ∀ (R G : Type) [CommRing R] [Group G] [Finite G] (z : MonoidAlgebra R G), z ∈ Subalgebra.center R (MonoidAlgebra R G) → z ∈ Submodule.span R ((MonoidAlgebra.mapRingHom G (Int.castRingHom R)) '' {c : MonoidAlgebra ℤ G | ∀ a, c * a = a * c}) :=
  fun R G _ _ _ z hz => GlobalTheory.GroupAlg.ClassSum.mem_span R G z hz
end GlobalTheory.GroupAlg
