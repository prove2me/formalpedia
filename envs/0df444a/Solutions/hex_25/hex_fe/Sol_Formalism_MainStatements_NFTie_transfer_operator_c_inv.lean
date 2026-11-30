-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.transfer_operator_c_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:37.077956+00:00
-- url     : https://prove2.me/submissions/6f17346e-e68c-4005-a381-3eda5dc2867b

import Definitions.hex_d6.hex_56.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_NFTieProv
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
import Theorems.hex_88.hex_d2.Thm_Formalism_MainStatements_NFTie_tr_opmul
import Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc
import Theorems.hex_df.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_coordE_vc
import Theorems.hex_fd.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_inv_coordQ_apply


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
variable (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
  (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
include hpl hk he
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (l : Fin P.r) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    tr P Bs e (X.op l 2 Φ) = MA.actA P (MA.ciA P (MA.DQ P) l) (tr P Bs e Φ) := by
  rw [MA.ciA, actA_sc]
  exact tr_opmul hpl hk he X l 2 (fun c => (c l)⁻¹) (fun _ _ _ => rfl) (Ring.inverse (MA.coordQ (M.vc l)))
    (fun q => by rw [inv_coordQ_apply _ (fun x hx => by rw [coordE_vc]; exact hx.1 _), coordE_vc]) Φ
end Formalism.MainStatements.NFTie
