-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.conjProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:25:23.786134+00:00
-- url     : https://prove2.me/submissions/a45a005d-59cb-45d0-b52c-3ab0b8fedf7f

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Theorems.hex_12.hex_d8.Thm_PositivityTheory_RgGu_NR_ConjProd_conjEquiv_piTensor
import Theorems.hex_6f.hex_36.Thm_PositivityTheory_RgGu_NR_ConjProd_conjEquiv_parInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open ConjProd
namespace PositivityTheory.RgGu.NR
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ConjProd k := by
  intro h N d hd X Y _ _ _ _ π σ hc
  exact conjEquiv_parInd _ _ _ (conjEquiv_piTensor π σ hc)
end PositivityTheory.RgGu.NR
