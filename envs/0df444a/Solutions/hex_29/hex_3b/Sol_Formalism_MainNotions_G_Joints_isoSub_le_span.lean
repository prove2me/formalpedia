-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSub_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:22.946316+00:00
-- url     : https://prove2.me/submissions/a8aaba4e-ebba-4dd7-ad8e-9ac2ec0407a6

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (mu : Fin n → ℤ) (Om : Set (Fin n → ℤ)) (h : mu ∈ Om) :
    isoSub E mu ≤ Submodule.span K (isoSet E Om ⊤) := by
  refine Submodule.span_mono ?_
  rintro x ⟨u, hu, v, hv, rfl⟩
  exact ⟨mu, h, v, trivial, hv, u, hu, rfl⟩
end Formalism.MainNotions.G.Joints
