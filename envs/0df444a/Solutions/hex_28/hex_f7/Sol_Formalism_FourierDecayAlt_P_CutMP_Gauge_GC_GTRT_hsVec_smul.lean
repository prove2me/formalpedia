-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRT.hsVec_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:59:53.082344+00:00
-- url     : https://prove2.me/submissions/d926d71e-871a-4f3b-9dbc-678075c6b826

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_e8.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRTrans
import Theorems.hex_48.hex_33.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_hsVec_smul
import Theorems.hex_f1.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul
import Theorems.hex_4d.hex_03.Thm_P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRT
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem solution (c : ℂ) (A : Wq →L[ℂ] Wp) : B.hsVec (c • A) = c • B.hsVec A := by
  exact P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7 (c) (A)
