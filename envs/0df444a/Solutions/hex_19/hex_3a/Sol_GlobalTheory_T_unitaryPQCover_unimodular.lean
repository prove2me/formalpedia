-- Prove2me | solution 1 for GlobalTheory.T.unitaryPQCover_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:08:19.692443+00:00
-- url     : https://prove2.me/submissions/bb75419b-594c-403a-8d03-e3838aa4cd8d

import Mathlib
import Definitions.hex_87.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodular
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodularStatement
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_coverUnitary_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (T : GrpData p q), T.haar.IsMulRightInvariant ∧ T.haar.IsInvInvariant ∧ LocallyCompactSpace T.G ∧ SecondCountableTopology T.G ∧ T2Space T.G := by
  first | exact @GlobalTheory.coverUnitary_unimodular | exact GlobalTheory.coverUnitary_unimodular | (intros; apply GlobalTheory.coverUnitary_unimodular <;> assumption)
end _root_.GlobalTheory.T
