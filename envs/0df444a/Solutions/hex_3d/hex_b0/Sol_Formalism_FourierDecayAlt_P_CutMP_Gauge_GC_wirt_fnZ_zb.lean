-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.wirt_fnZ_zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:44:25.06827+00:00
-- url     : https://prove2.me/submissions/2e218e60-8ae0-46e3-8f9f-9dcd453f3ef2

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_d1.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fnZ_ev_eq
import Theorems.hex_46.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fderiv_snd_comp
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
theorem _root_.solution {v : ℂ → ℂ} (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v (Ann P)) (q : Qp P.r P.TT) :
    wirt M.vzb (MA.ext ((fnZ P v : SmQ P.r P.TT) : Qp P.r P.TT → ℂ)) q.1 = NF.dZb v q.1.2 := by
  have h1 : fderiv ℝ (MA.ext ((fnZ P v : SmQ P.r P.TT) : Qp P.r P.TT → ℂ)) q.1 =
      (fderiv ℝ v q.1.2).comp (ContinuousLinearMap.snd ℝ _ _) :=
    (fnZ_ev_eq P hv q).fderiv_eq.trans (fderiv_snd_comp P hv q)
  unfold MA.wirt
  rw [h1]
  simp [MA.dirE, M.vzb, NF.dZb] <;> ring
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
