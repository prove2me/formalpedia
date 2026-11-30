-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.model_locality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:07:47.101408+00:00
-- url     : https://prove2.me/submissions/ed008bd6-7290-4b6c-a454-1ce706b7e723

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_7c.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_QQr
import Theorems.hex_00.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smq_sum_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : ModelLocal := by
  intro P f g c V hV hag Y a b ρ q hq hqV
  have hE := entOK_QQr P Y a b
  show ((∑ π', (MA.QQr P (MA.DQ P) Y a b ρ π').1 (f π') : MA.SmQ P.r P.TT) : MA.Qp P.r P.TT → ℂ) q =
    ((∑ π', (MA.QQr P (MA.DQ P) Y a b ρ π').1 (g π') : MA.SmQ P.r P.TT) : MA.Qp P.r P.TT → ℂ) q
  refine (smq_sum_apply (r := P.r) (TT := P.TT) Finset.univ
    (fun π' => (MA.QQr P (MA.DQ P) Y a b ρ π').1 (f π')) q).trans ?_
  refine Eq.trans ?_ (smq_sum_apply (r := P.r) (TT := P.TT) Finset.univ
    (fun π' => (MA.QQr P (MA.DQ P) Y a b ρ π').1 (g π')) q).symm
  exact Finset.sum_congr rfl fun π' _ =>
    hE ρ π' (f π') (g π') c V hV (fun q' hq' hq'V => hag π' q' hq' hq'V) q hq hqV
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
