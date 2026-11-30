-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:50:06.561437+00:00
-- url     : https://prove2.me/submissions/e5ccb123-b946-4501-ba69-5a4000c6e0bf

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_8c.hex_8a.Thm_Formalism_MainNotions_G_Joints_LGe_zero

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
variable {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {k : ℤ} {a : LaurentPolynomial B} (h : LGe k a) :
    PGe k (C a : MvPolynomial σ (LaurentPolynomial B)) := by
  intro m; rw [MvPolynomial.coeff_C]; split_ifs
  · exact h
  · exact LGe_zero k
end Formalism.MainNotions.G.Joints
