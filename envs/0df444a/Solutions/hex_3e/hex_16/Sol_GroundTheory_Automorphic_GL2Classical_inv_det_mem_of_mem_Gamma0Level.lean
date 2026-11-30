-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.inv_det_mem_of_mem_Gamma0Level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:46.008312+00:00
-- url     : https://prove2.me/submissions/ce50c8ac-b3ac-4267-b57b-4fdffbfd39ac

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {k : FiniteAdelicGL ℚ 2} (hk : k ∈ Gamma0Level N) :
    ((Matrix.GeneralLinearGroup.det k)⁻¹ : 𝔸fˣ).val ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by
  have h2 := ((mem_integralFiniteGL_iff ℚ 2).1 hk.1).2
  have := det_mem_of_forall_mem (integralFiniteAdeles (𝓞 ℚ) ℚ) h2
  rwa [← Matrix.GeneralLinearGroup.val_det_apply, map_inv] at this
end GroundTheory.Automorphic.GL2Classical
