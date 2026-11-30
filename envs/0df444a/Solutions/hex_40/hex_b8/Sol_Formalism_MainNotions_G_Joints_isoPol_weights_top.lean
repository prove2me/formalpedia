-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoPol_weights_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:50.998689+00:00
-- url     : https://prove2.me/submissions/74f287c5-80f5-4d57-9e0e-c2646baf1d9f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_f1.hex_e0.Thm_Formalism_MainNotions_G_Joints_isoPol_monomial_weight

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (LL : Letters ι) (S : Set ι) :
    (⨆ mu : Fin r → ℤ, weightSp (glOps K r LL S) mu) = ⊤ := by
  rw [eq_top_iff]
  intro F _
  induction F using MvPolynomial.induction_on' with
  | monomial m c => exact Submodule.mem_iSup_of_mem _ (isoPol_monomial_weight LL S m c)
  | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
end Formalism.MainNotions.G.Joints
