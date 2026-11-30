-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_pos_regular_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:28.796876+00:00
-- url     : https://prove2.me/submissions/96a1a4eb-db3a-4160-a2c0-9fbea0a1a891

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominantStatement
import Theorems.hex_ba.hex_e4.Thm_GlobalTheory_FlagDegSign_flagDeg_pos_and_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (lam : ι → Fin N → ℝ), (RegDom lam → 0 < flagDeg ι N lam) ∧ (Dom lam → 0 ≤ flagDeg ι N lam) := by
  first | exact @GlobalTheory.FlagDegSign.flagDeg_pos_and_nonneg | exact GlobalTheory.FlagDegSign.flagDeg_pos_and_nonneg | (intros; apply GlobalTheory.FlagDegSign.flagDeg_pos_and_nonneg <;> assumption)
end _root_.GlobalTheory.T
