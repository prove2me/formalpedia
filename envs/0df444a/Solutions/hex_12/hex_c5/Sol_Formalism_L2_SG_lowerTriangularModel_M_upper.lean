-- Prove2me | solution 1 for Formalism.L2.SG.lowerTriangularModel.M_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:22.943873+00:00
-- url     : https://prove2.me/submissions/3f9232d2-1257-4642-ad37-880922c13173

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_c2.hex_20.Thm_Formalism_L2_SG_lowerTriangularModel_low_bt
import Theorems.hex_f5.hex_a6.Thm_Formalism_L2_SG_lowerTriangularModel_isUnit_low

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
theorem _root_.solution (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) (i j : Fin m) (h : i < j) : M w y i j = 0 := by
  haveI := Matrix.invertibleOfIsUnitDet (L y) (isUnit_low w y)
  exact Matrix.blockTriangular_inv_of_blockTriangular (low_bt w y) h
end Formalism.L2.SG.lowerTriangularModel
