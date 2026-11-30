-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.theoremA_of_levi_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:08:07.540246+00:00
-- url     : https://prove2.me/submissions/3d7329ed-3fc8-4506-a92f-f1880d8b19dd

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_4a.hex_cc.Thm_PositivityTheory_PfBern_ThmA_theoremA_of_transpose
import Theorems.hex_20.hex_fa.Thm_GlobalTheory_BZMir_glEmb_mem_Mir


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution (hB : LeviTransposeInv k) : TheoremA k := by
  unfold LeviTransposeInv at hB
  refine theoremA_of_transpose ?_
  unfold MirTransposeInv
  intro n hn T hP
  exact hB n hn T fun g => hP _ (glEmb_mem_Mir k n g)
end PositivityTheory.PfBern.ThmA
