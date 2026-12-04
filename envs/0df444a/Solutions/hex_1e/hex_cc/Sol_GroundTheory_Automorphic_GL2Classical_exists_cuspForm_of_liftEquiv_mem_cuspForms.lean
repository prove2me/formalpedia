-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_cuspForm_of_liftEquiv_mem_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:34.296204+00:00
-- url     : https://prove2.me/submissions/3dbcfcda-ac3e-4492-80cf-0a114e5243d1

import Mathlib
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Theorems.hex_f3.hex_87.Thm_GroundTheory_Automorphic_GL2Classical_exists_cuspForm_of_isCuspidal_liftEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∈ cuspForms ℚ 2) :
    ∃ F : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k, (F : ℍ → ℂ) = f :=
  exists_cuspForm_of_isCuspidal_liftEquiv f hf.2
end GroundTheory.Automorphic.GL2Classical
