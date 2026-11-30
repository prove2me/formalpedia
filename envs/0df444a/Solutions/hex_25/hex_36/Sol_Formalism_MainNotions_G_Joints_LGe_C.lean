-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.LGe_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:54:20.441222+00:00
-- url     : https://prove2.me/submissions/cf3c9817-f539-4421-95f1-0a367f015c06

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
variable {B : Type*} [CommRing B]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (a : B) : LGe 0 (LaurentPolynomial.C a) := by
  intro e he
  have h : (LaurentPolynomial.C a).coeff e ≠ 0 := Finsupp.mem_support_iff.1 he
  rw [LaurentPolynomial.C_apply] at h
  by_contra hc
  apply h; rw [if_neg]; rintro rfl; exact hc le_rfl
end Formalism.MainNotions.G.Joints
