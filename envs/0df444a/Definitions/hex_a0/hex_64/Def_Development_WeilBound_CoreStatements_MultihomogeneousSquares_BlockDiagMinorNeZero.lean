-- Prove2me | Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:23.613696+00:00
-- url     : https://prove2.me/theorems/a064f370-2881-54d8-9e00-7f02cb35846a
-- title:
--   Block Diag Minor Ne Zero
-- statement:
--   Definitions and structural lemmas for Block Diag Minor Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/BlockDiagMinorNeZero.lean

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements.Sing
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
  GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
section Val
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
end Val
end SquareStatements.Sing


