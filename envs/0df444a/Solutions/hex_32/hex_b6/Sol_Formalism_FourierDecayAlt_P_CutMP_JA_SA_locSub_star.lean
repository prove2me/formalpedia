-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.locSub_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:52.271165+00:00
-- url     : https://prove2.me/submissions/1415484b-c059-4dbf-bd46-5dc60eda58d3

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {a : (DQ P).Pr} (ha : a ∈ locSub P) : star a ∈ locSub P := ⟨ha.2, ha.1⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
