-- Prove2me | solution 1 for GlobalTheory.T.inv_le_sizeQ_above_orthogonal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:00.879101+00:00
-- url     : https://prove2.me/submissions/db958bc9-b9ce-461c-bdf8-410f343ccc46

import Mathlib
import Definitions.hex_66.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturated
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
import Theorems.hex_a0.hex_a3.Thm_GlobalTheory_Count_PerpSize_inv_le_sizeQ_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hi : ℝ), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) R → 0 < hi → largestSize (bas I) (frm I x) R ≤ hi → ∀ N, perpIn I x R < N → N ≤ lamX I x → hi⁻¹ ≤ sizeQ (bas I) (frm I x) N (perpIn I x R) := by
  first | exact @GlobalTheory.Count.PerpSize.inv_le_sizeQ_perp | exact GlobalTheory.Count.PerpSize.inv_le_sizeQ_perp | (intros; apply GlobalTheory.Count.PerpSize.inv_le_sizeQ_perp <;> assumption)
end _root_.GlobalTheory.T
