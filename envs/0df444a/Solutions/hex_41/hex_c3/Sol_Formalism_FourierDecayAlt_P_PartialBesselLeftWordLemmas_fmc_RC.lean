-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.fmc_RC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:49:40.295632+00:00
-- url     : https://prove2.me/submissions/cd91cbaa-a37e-47ae-8a2e-61baabd3c3a3

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution (k p ρ : ℕ) : IsFiniteMeasureOnCompacts (U.muRC k p ρ) := by
  unfold U.muRC
  have h0 : IsFiniteMeasureOnCompacts (volume : Measure (Fin p → ℂ)) := by rw [volume_pi]; infer_instance
  have h1 : IsFiniteMeasureOnCompacts (volume : Measure (G.UT p → ℂ)) := by rw [volume_pi]; infer_instance
  have h2 : IsFiniteMeasureOnCompacts (volume : Measure (Fin p → ℝ)) := by rw [volume_pi]; infer_instance
  have h3 : IsFiniteMeasureOnCompacts (volume : Measure (Fin (2 * ρ + k + 1) → Fin p → ℂ)) := by
    rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure (Fin p → ℝ)) := by rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure (G.UT p → ℂ)) := by rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure ((G.UT p → ℂ) × (Fin p → ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h4 : IsFiniteMeasureOnCompacts (volume : Measure ((G.UT p → ℂ) × (Fin p → ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
