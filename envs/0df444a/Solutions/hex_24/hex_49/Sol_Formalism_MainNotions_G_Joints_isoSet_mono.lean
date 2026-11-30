-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSet_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:27:59.817838+00:00
-- url     : https://prove2.me/submissions/bfe2eeb0-ae07-477f-b8e3-42a378a77025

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
theorem _root_.solution (Om : Set (Fin n → ℤ)) {P P' : Submodule K V} (h : P ≤ P') : isoSet E Om P ⊆ isoSet E Om P' := by
  rintro x ⟨nu, hnu, v, hv, hh⟩
  exact ⟨nu, hnu, v, h hv, hh⟩
end Formalism.MainNotions.G.Joints
