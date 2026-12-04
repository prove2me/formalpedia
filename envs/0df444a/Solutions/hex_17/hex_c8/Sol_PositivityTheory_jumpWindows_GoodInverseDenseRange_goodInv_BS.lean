-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_BS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:43:15.574059+00:00
-- url     : https://prove2.me/submissions/f18a39a9-7f55-4520-8339-cf3c51150f08

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_6e.hex_56.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_field
import Theorems.hex_79.hex_85.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_pi
import Theorems.hex_73.hex_3f.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution (S : Finset (Pl E)) : GoodInv (BS S) :=
  goodInv_prod (goodInv_pi fun _ => goodInv_field _) (goodInv_pi fun _ => goodInv_field ℂ)
end PositivityTheory.jumpWindows.GoodInverseDenseRange
