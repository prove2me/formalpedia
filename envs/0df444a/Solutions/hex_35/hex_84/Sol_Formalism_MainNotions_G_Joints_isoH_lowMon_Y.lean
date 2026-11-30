-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoH_lowMon_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:20.496773+00:00
-- url     : https://prove2.me/submissions/2b147e88-1275-4918-a970-722a7b0408b4

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_fe.hex_3f.Thm_Formalism_MainNotions_G_Joints_isoH_Y_low
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v)
    (u : Module.End K V) (hu : u ∈ isoH_lowMon E) : ∀ y ∈ isoH_Y E lam v, u y ∈ isoH_Y E lam v := by
  unfold isoH_lowMon at hu
  induction hu using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨c, d, hcd, rfl⟩ := hF
    exact isoH_Y_low E h lam v hv c d hcd
  | one => exact fun y hy => hy
  | mul y z _ _ hy hz => exact fun x hx => hy _ (hz x hx)
end Formalism.MainNotions.G.Joints
