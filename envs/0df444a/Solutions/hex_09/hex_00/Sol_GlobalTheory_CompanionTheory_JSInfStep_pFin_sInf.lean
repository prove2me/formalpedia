-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSInfStep.pFin_sInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:46.120666+00:00
-- url     : https://prove2.me/submissions/5f5e456a-a2aa-4967-a080-486bc19ce04c

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSInfStep
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.JSInfStep
theorem _root_.solution (x : Cinf E) : pFin E (sInf E x) = 0 := rfl
end GlobalTheory.CompanionTheory.JSInfStep
