-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.mul_conjCoordinate_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:48:41.297729+00:00
-- url     : https://prove2.me/submissions/7519bc91-783d-4468-ae7d-1e20ba1e421f

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (f : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    ((show SmQ P.r P.TT from ((MA.DQ P).zbP).1 f) : Qp P.r P.TT → ℂ) q = star q.1.2 * (f : Qp P.r P.TT → ℂ) q := by
  show MA.coordE M.vzb q.1 * (f : Qp P.r P.TT → ℂ) q = star q.1.2 * (f : Qp P.r P.TT → ℂ) q
  congr 1
  first
  | (simp [MA.coordE, MA.zE, M.vzb]; done)
  | (simp [MA.coordE, MA.zE, M.vzb]; rfl)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
