-- Prove2me | solution 1 for Formalism.L2.SG.lowerTriangularModel.low_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:23:49.75262+00:00
-- url     : https://prove2.me/submissions/6de6e10e-34f4-42f2-83d0-5ce59c5a23da

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_a3.hex_e9.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_apply
import Theorems.hex_2d.hex_b4.Thm_Formalism_FourierDecayAlt_P_S3x7_low_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.lowerTriangularModel
variable {m : ℕ} (w : Equiv.Perm (Fin m))
local notation "L" => Formalism.FourierDecayAlt.P.Dx2.Rad.low w
namespace Formalism.L2.SG.lowerTriangularModel
theorem _root_.solution (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) (i : Fin m) : L y i i = 1 := by
  rw [Formalism.FourierDecayAlt.P.Dx2.Rad.low_apply, Matrix.one_apply_eq, dif_neg (fun h => lt_irrefl _ h.1), add_zero]
end Formalism.L2.SG.lowerTriangularModel
