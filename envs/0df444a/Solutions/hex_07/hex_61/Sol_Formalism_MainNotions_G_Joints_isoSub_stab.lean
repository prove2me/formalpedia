-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSub_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:48:58.891466+00:00
-- url     : https://prove2.me/submissions/3beae77a-f26b-4308-8853-2d179b3d81ca

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_ba.hex_2a.Thm_Formalism_MainNotions_G_Joints_isoH_E_mem_Umon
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
theorem _root_.solution (E : GLOps n K V) (mu : Fin n → ℤ) : Stab E (isoSub E mu) := by
  intro a b x hx
  unfold isoSub at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    exact Submodule.subset_span ⟨E a b * u, (Umon E).mul_mem (isoH_E_mem_Umon E a b) hu, v, hv, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
end Formalism.MainNotions.G.Joints
