-- Prove2me | solution 2 for GlobalTheory.T.crystalline_quotient_tensor_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:49.106483+00:00
-- url     : https://prove2.me/submissions/84e0c0e9-013b-4ce6-aeb9-58bf51a104e4

import Mathlib
import Definitions.hex_3c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDual
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_34.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDualStatement
import Theorems.hex_eb.hex_25.Thm_GlobalTheory_RegularRing_quot_tensor_dual_crys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), GlobalTheory.Per.IsStd P AI → GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocQuotCrys l P ∧ GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocTensorCrys l P ∧ GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocDualCrys l P := by
  first | exact @GlobalTheory.RegularRing.quot_tensor_dual_crys | exact GlobalTheory.RegularRing.quot_tensor_dual_crys | (intros; apply GlobalTheory.RegularRing.quot_tensor_dual_crys <;> assumption)
end _root_.GlobalTheory.T
