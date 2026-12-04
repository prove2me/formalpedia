-- Prove2me | solution 1 for GlobalTheory.T.bcris_regular_surjections_of_fontaine_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:34.230679+00:00
-- url     : https://prove2.me/submissions/450a0977-c281-47b0-960f-03a1d79e2dd9

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularSurjectionsOfFontaineTheorem
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularSurjectionsOfFontaineTheoremStatement
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_MemLoc_TiedRegular_regular_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → (∀ (K : FinExt l) (b : P.R.B), b ≠ 0 → (∀ g ∈ GK K, ∃ x : ℚ_[l], P.actQ g b = x • b) → IsUnit b) ∧ (∀ u : P.R.B, ∃ x, x - P.φB x = u) ∧ ∀ (K : FinExt l) (w : P.R.BdR), ∃ x : P.R.B, P.φB x = x ∧ P.ιB x - w ∈ (P.PD K).Fil 0 := by
  first | exact @GlobalTheory.MemLoc.TiedRegular.regular_onto | exact GlobalTheory.MemLoc.TiedRegular.regular_onto | (intros; apply GlobalTheory.MemLoc.TiedRegular.regular_onto <;> assumption)
end _root_.GlobalTheory.T
