-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spTop.isSmooth_prinSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:27:10.291946+00:00
-- url     : https://prove2.me/submissions/ae4ed528-2e76-4faa-b1f4-258d22c4ac18

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.TNZ.Grp.P_spTop
theorem _root_.solution {n : ℕ} (c : Fin n → kˣ →* ℂˣ) : IsSmooth (prinSeries c) :=
  isSmooth_parInd _ _
end UpperTheory.TNZ.Grp.P_spTop
