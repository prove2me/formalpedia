-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Gamma0Level_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:24.708609+00:00
-- url     : https://prove2.me/submissions/d3910ea2-7368-4dd5-9e22-039b324f39f7

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_69.hex_e7.Thm_GroundTheory_Automorphic_GL2Classical_Gamma0Level_le_integralFiniteGL
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : Gamma0Level 1 = integralFiniteGL ℚ 2 := by
  refine le_antisymm (Gamma0Level_le_integralFiniteGL 1) fun g hg => ⟨hg, ?_⟩
  exact ⟨_, ((mem_integralFiniteGL_iff ℚ 2).1 hg).1 1 0, by rw [Nat.cast_one, one_mul]⟩
end GroundTheory.Automorphic.GL2Classical
