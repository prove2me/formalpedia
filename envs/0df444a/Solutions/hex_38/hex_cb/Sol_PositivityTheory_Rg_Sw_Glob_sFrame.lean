-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.sFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:49:14.930829+00:00
-- url     : https://prove2.me/submissions/38bf5637-bc0d-4bcf-90ac-1c949f082087

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_48.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ExistsUnitaryDiag
import Theorems.hex_d1.hex_aa.Thm_PositivityTheory_Rg_Sw_Glob_frame_of_cartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix Formalism.IndefR.Datum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : SFrame := by
  intro D V τ s h
  exact frame_of_cartan _ _ h
end PositivityTheory.Rg.Sw.Glob
