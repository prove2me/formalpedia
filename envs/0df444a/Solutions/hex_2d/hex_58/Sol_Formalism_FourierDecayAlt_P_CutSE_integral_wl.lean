-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.integral_wl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:33:50.27579+00:00
-- url     : https://prove2.me/submissions/feb85576-ba24-469e-8b79-8c3c433c080c

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_1e.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOuterLeib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℂ} (hf : Integrable f ν)
    (hg : Integrable g ν) : ∫ x, wl (f x) (g x) ∂ν = wl (∫ x, f x ∂ν) (∫ x, g x ∂ν) := by
  unfold wl
  rw [integral_add (hf.smul_const _) (hg.smul_const _), integral_smul_const, integral_smul_const]
end Formalism.FourierDecayAlt.P.CutSE
