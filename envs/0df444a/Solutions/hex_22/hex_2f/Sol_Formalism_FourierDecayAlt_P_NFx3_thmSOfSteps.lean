-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.thmSOfSteps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:51:34.096511+00:00
-- url     : https://prove2.me/submissions/b915521b-f04c-422e-8c71-6d36d7a36765

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution : ThmSOfSteps := by
  intro h1 h2 h3 h4 h5 h6 hB hC hN hR P A _ _ _ L0 QQ κ hP hS
  obtain ⟨b, SS, hF, hRa, hCo⟩ := hB h1 h2 h3 P A L0 QQ κ hP hS
  obtain ⟨L, hE, hn, hns, hst, hcore, hent⟩ := hC P A L0 QQ κ b SS hP hS hF hRa hCo
  obtain ⟨hnorm, h11⟩ := hN h1 h2 h3 h4 h5 h6 P A L0 QQ κ b SS L hP hS hF hRa hCo hE hn hns hst hcore
    (fun Y => ⟨(hent Y).1, (hent Y).2.1⟩)
  refine ⟨⟨L, κ, SS⟩, hE, rfl, hst, (hR P A _).2 ⟨hcore, hnorm⟩, fun Y => ?_⟩
  ext a b
  fin_cases a <;> fin_cases b
  · exact h11 Y
  · exact (hent Y).2.1
  · exact (hent Y).1
  · exact (hent Y).2.2
end Formalism.FourierDecayAlt.P.NFx3
