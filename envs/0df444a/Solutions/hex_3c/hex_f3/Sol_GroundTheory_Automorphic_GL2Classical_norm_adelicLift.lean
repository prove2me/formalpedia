-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.norm_adelicLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:39:55.838057+00:00
-- url     : https://prove2.me/submissions/929076a5-a3c0-4d74-a3c1-9fee878416d2

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Theorems.hex_08.hex_26.Thm_GroundTheory_Automorphic_GL2Classical_norm_archLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ℍ → ℂ) (g : AdelicGL ℚ 2) :
    ∃ z : ℍ, ‖adelicLift N k f g‖ = Real.sqrt z.im ^ k * ‖f z‖ :=
  ⟨decompGL N g • I, norm_archLift f (decompGL_spec N g).1⟩
end GroundTheory.Automorphic.GL2Classical
