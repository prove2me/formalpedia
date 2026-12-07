-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH.count_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:26.022987+00:00
-- url     : https://prove2.me/submissions/ed368efe-2142-45b9-a523-cc12a33ee960

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH
namespace PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH
theorem _root_.solution (M : Multiset ℂ) (x : ℂ) : (sh M).count (x + 1) = M.count x := by
  rw [sh, Multiset.count_map_eq_count' _ _ (add_left_injective 1)]
end PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH
