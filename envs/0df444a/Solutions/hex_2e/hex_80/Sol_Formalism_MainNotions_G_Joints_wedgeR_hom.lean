-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.wedgeR_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:11.856222+00:00
-- url     : https://prove2.me/submissions/c9688117-2f4e-44ee-9ae1-a3a1fc8ebee4

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_G_Joints_HomD_sign
import Theorems.hex_1d.hex_a0.Thm_Formalism_MainNotions_G_Joints_HomD_X_mul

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (j0 : Fin N) (K : Finset (Fin n) → MvPolynomial (Fin N × Fin n) R) (hK : ∀ J, HomD de (K J))
    (J : Finset (Fin n)) : HomD (fun i => (if i = j0 then 1 else 0) + de i) (wedgeR (letVec R j0) K J) := by
  unfold wedgeR
  refine HomD.sum _ _ fun m _ => ?_
  rw [mul_assoc]
  exact HomD.sign _ (HomD.X_mul j0 m (hK _))
end Formalism.MainNotions.G.Joints
