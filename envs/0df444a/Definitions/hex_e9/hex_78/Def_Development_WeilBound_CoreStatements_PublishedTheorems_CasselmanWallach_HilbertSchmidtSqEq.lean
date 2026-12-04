-- Prove2me | Definitions.hex_e9.hex_78.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HilbertSchmidtSqEq
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HilbertSchmidtSqEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:30.983935+00:00
-- url     : https://prove2.me/theorems/e9789a85-ff72-5789-b652-188a9b41ba9b
-- title:
--   Hilbert Schmidt Sq Eq
-- statement:
--   Definitions and structural lemmas for Hilbert Schmidt Sq Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
namespace PositivityTheory.CW.MatrixActionLinear
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
end PositivityTheory.CW.MatrixActionLinear
namespace PositivityTheory.CW
end PositivityTheory.CW
end


