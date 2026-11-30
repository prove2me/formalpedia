-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.trJB_of_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:45.451316+00:00
-- url     : https://prove2.me/submissions/69093cbc-44db-49fd-9f3d-7343afe13edd

import Definitions.hex_d6.hex_56.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_NFTieProv
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
import Theorems.hex_84.hex_34.Thm_Formalism_MainStatements_NFTie_tr_eq
import Theorems.hex_01.hex_81.Thm_Formalism_MainStatements_NFTie_trR_congr
import Theorems.hex_94.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_tc_rawJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') {Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (h : Top.IsRadOf P Bs Φ F) : trJB P Bs e (B.JF Bs F) = tr P Bs e Φ := by
  rw [tr_eq, trR_congr hpl h]
  funext ρ
  show MA.toSm P (rawJ P Bs e _ ρ) = _
  rw [tc_rawJ]
  rfl
end Formalism.MainStatements.NFTie
