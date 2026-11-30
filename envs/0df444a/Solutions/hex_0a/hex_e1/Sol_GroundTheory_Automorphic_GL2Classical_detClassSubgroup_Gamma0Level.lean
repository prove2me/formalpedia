-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.detClassSubgroup_Gamma0Level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:35.226356+00:00
-- url     : https://prove2.me/submissions/25a3a2d9-fe24-47ed-98a8-f7bd2527b3e5

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_03.hex_5f.Thm_GroundTheory_Automorphic_GL2Classical_finiteLevel_le_map_det
import Theorems.hex_af.hex_3f.Thm_GroundTheory_Automorphic_GL2Classical_unitEmbedding_range_sup_finiteLevel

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
theorem _root_.solution : detClassSubgroup ℚ 2 (Gamma0Level N) = ⊤ := by
  rw [eq_top_iff, ← unitEmbedding_range_sup_finiteLevel]
  exact sup_le le_sup_left ((finiteLevel_le_map_det N).trans le_sup_right)
end GroundTheory.Automorphic.GL2Classical
