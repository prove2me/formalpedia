-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.isExtAt_entire
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:30.74341+00:00
-- url     : https://prove2.me/submissions/7c49ebfb-ce3b-4f55-969e-d2a25046153a

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s₀ : ℂ) : IsExtAt f s₀ f :=
  (isMerExt_self isRightDomain_univ fun z _ => (hf.analyticAt z).meromorphicAt).isExtAt trivial
end PositivityTheory.SiegelWeilFormula.AStep
