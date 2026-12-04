-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:52.773839+00:00
-- url     : https://prove2.me/submissions/6ae6a281-1db2-418f-9de8-ae2420927c89

import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Theorems.hex_25.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_actA_sc
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_36.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GT_gauge_function_holds
import Theorems.hex_2e.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_ggiP
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_zP
import Theorems.hex_1b.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_zbP
import Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
theorem _root_.solution (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) [FiniteDimensional ℂ Wp]
    (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (hH : GTHyp P Bs X d)
    (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (ρ : M.Ty P)
    (q : MA.Qp P.r P.TT) :
    vl P Bs e (d.L.ζ.1 Φ) ρ q = q.1.2 * vl P Bs e Φ ρ q ∧
    vl P Bs e (d.L.ζb.1 Φ) ρ q = star q.1.2 * vl P Bs e Φ ρ q ∧
    vl P Bs e (d.L.GGi.1 Φ) ρ q = ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q := by
  obtain ⟨f1, -, f3, -, -, f6⟩ := GT.gauge_function_holds Wp Wq P Bs X d hH e Φ
  refine ⟨?_, ?_, ?_⟩
  · unfold vl
    rw [show trR P Bs e (d.L.ζ.1 Φ) ρ = _ from congrFun f1 ρ]
    exact (congrArg (fun g : MA.SmQ P.r P.TT => (g : MA.Qp P.r P.TT → ℂ) q) (actA_sc P _ _ ρ)).trans
      (mulQ_zP P _ q)
  · unfold vl
    rw [show trR P Bs e (d.L.ζb.1 Φ) ρ = _ from congrFun f3 ρ]
    exact (congrArg (fun g : MA.SmQ P.r P.TT => (g : MA.Qp P.r P.TT → ℂ) q) (actA_sc P _ _ ρ)).trans
      (mulQ_zbP P _ q)
  · unfold vl
    rw [show trR P Bs e (d.L.GGi.1 Φ) ρ = _ from congrFun f6 ρ]
    exact (congrArg (fun g : MA.SmQ P.r P.TT => (g : MA.Qp P.r P.TT → ℂ) q) (actA_sc P _ _ ρ)).trans
      (mulQ_ggiP P _ q)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
