-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:39.930294+00:00
-- url     : https://prove2.me/submissions/6b73c903-c7d1-4e0e-ab41-bb85f5ffb84e

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_9b.hex_d0.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_mul_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (j : ℤ) (g : GL (Fin m) F) :
    centralUnif F m ^ j * g = g * centralUnif F m ^ j :=
  ((Commute.zpow_left (centralUnif_mul_comm g) j)).eq
end GroundTheory.Automorphic.GodementJacquet
