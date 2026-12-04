-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R1.inv_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:25:18.715906+00:00
-- url     : https://prove2.me/submissions/87d3b5fe-6644-44a5-abda-524755ecbea2

import Definitions.hex_85.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GramComb
import Definitions.hex_2f.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DetNeOfTotPos
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_47.hex_cd.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_det_updateRow_last_single
import Theorems.hex_e5.hex_30.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_leadMinorE_prev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.SG.Pf.Cnt.R1
theorem _root_.solution (Z : MatZ D) (hdet : Z.det ≠ 0) :
    Z⁻¹ (Fin.last D.R.rS) (Fin.last D.R.rS) = leadMinorE Z D.R.rS / Z.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
    PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_updateRow_last_single, ← PI.UnitaryGroupMassFormula.CntFormula.DetGa.leadMinorE_prev D Z,
    Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
end Formalism.L2.SG.Pf.Cnt.R1
