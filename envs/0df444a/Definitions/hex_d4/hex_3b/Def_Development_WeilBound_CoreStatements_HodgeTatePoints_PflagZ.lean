-- Prove2me | Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:09.759648+00:00
-- url     : https://prove2.me/theorems/d43bc754-4a3d-589a-8f1c-496d6058e889
-- title:
--   Pflag Z
-- statement:
--   Definitions and structural lemmas for Pflag Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PflagZ.lean

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinear
import Definitions.hex_bf.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariant
import Definitions.hex_71.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumProductExpansion
import Definitions.hex_e2.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinearSubst
import Definitions.hex_50.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HsymmDualRootsTrivNumZero
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
namespace PositivityTheory.HtPt.Pflag
def idxList {N : ℕ} (α : Fin N → ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun i => List.replicate (α i) i
section
variable (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
  [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F))
end
end PositivityTheory.HtPt.Pflag


