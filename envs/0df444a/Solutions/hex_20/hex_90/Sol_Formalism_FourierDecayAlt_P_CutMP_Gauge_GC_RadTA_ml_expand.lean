-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA.ml_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:45.996374+00:00
-- url     : https://prove2.me/submissions/e2eacbfa-e6b1-4c84-ba3d-a6efbfd2f9d8

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_3b.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTAsmA
import Theorems.hex_de.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadTA_sum_crd
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
theorem _root_.solution {j : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) E) (v : ℂ) :
    m (fun _ => v) = ∑ s : Fin j → Fin 2, (∏ i, crd (s i) v) • m (fun i => e2 (s i)) := by
  have h : (fun _ : Fin j => v) = fun _ => ∑ t : Fin 2, crd t v • e2 t := funext fun _ => (sum_crd v).symm
  rw [h, m.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact m.map_smul_univ (fun i => crd (s i) v) (fun i => e2 (s i))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
