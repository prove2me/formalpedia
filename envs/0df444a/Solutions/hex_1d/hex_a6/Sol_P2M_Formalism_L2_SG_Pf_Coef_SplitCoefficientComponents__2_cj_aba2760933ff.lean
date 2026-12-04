-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_cj_aba2760933ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:28.02752+00:00
-- url     : https://prove2.me/submissions/85e24694-4e7d-4171-bc21-f25c8431225e

import Mathlib
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_ad.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentMatrixMapSecondComponent
import Theorems.hex_e9.hex_63.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7
import Theorems.hex_e0.hex_43.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  (M : Formalism.MainNotions.S.Loc.Model F E) (g : Formalism.MainNotions.S.Loc.SplitG M.L)
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution (x : E) : π2 M g (M.L.cj x) = π1 M g x := by
  rw [π2_apply, g.e_cj, π1_apply, Prod.snd_swap]
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
