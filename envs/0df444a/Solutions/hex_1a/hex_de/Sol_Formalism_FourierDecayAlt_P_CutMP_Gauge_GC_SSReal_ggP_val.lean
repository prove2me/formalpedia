-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.ggP_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:57:37.947393+00:00
-- url     : https://prove2.me/submissions/c0340e03-065a-434a-987f-87b202130d22

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb
import Theorems.hex_5b.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
theorem _root_.solution (P : M.Par) (f : MA.SmQ P.r P.TT) (q : MA.Qp P.r P.TT) :
    ((show MA.SmQ P.r P.TT from ((MA.DQ P).ggP P.TT).1 f) : MA.Qp P.r P.TT → ℂ) q =
      ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ)) * (f : MA.Qp P.r P.TT → ℂ) q := by
  show ((ggQ P.r P.TT : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q * (f : Qp P.r P.TT → ℂ) q = _
  rw [gg_apply, coordE_vz, coordE_vzb, Complex.mul_conj]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
