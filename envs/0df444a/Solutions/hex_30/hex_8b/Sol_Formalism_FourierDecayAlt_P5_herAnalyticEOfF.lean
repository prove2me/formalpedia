-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.herAnalyticEOfF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:12.768017+00:00
-- url     : https://prove2.me/submissions/e8e2daad-af8c-4dfe-aa7d-008391baedfc

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (hM : TopDensMeasAll) (hF : HerAnalyticFAll) : HerAnalyticEAll := by
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  obtain ⟨hAdj, hSD, hFI⟩ := hF Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  exact ⟨hAdj, hSD, hFI, hM Wp Wq S P z z' π π' μ L st _⟩
end Formalism.FourierDecayAlt.P5
