-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:22:12.487586+00:00
-- url     : https://prove2.me/submissions/7bde0ac4-03ce-49e8-915f-65bf22bd7bb4

import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_45.hex_06.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_actA_nabA
import Theorems.hex_aa.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_actA_nabsA
import Theorems.hex_2e.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_ggiP
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_zP
import Theorems.hex_1b.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mulQ_zbP
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_f0.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mulQ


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
theorem _root_.solution (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
    (hn : NabF P Bs d e) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (ρ : M.Ty P) (q : MA.Qp P.r P.TT) :
    vl P Bs e (d.L.nab.1 Φ) ρ q = (dzQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
        (M.aC P ρ : ℂ) * (star q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q)) ∧
    vl P Bs e (d.L.nabs.1 Φ) ρ q = -(dzbQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
        (M.aC P ρ : ℂ) * (q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q)) := by
  refine ⟨?_, ?_⟩
  · unfold vl
    rw [show trR P Bs e (d.L.nab.1 Φ) ρ = _ from congrFun (hn Φ).1 ρ, actA_nabA]
    show (dzQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
      (M.aC P ρ : ℂ) * ((mulQ P (MA.DQ P).zbP (mulQ P ((MA.DQ P).ggiP P.TT) (trR P Bs e Φ ρ)) :
        MA.SmQ P.r P.TT) : MA.Qp P.r P.TT → ℂ) q = _
    rw [mulQ_zbP, mulQ_ggiP]
  · unfold vl
    rw [show trR P Bs e (d.L.nabs.1 Φ) ρ = _ from congrFun (hn Φ).2 ρ, actA_nabsA]
    show -(dzbQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
      (M.aC P ρ : ℂ) * ((mulQ P (MA.DQ P).zP (mulQ P ((MA.DQ P).ggiP P.TT) (trR P Bs e Φ ρ)) :
        MA.SmQ P.r P.TT) : MA.Qp P.r P.TT → ℂ) q = _
    rw [mulQ_zP, mulQ_ggiP]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
