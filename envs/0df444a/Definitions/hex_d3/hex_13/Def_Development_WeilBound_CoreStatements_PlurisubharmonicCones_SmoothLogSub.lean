-- Prove2me | Definitions.hex_d3.hex_13.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SmoothLogSub
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_SmoothLogSub
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:59:13.716696+00:00
-- url     : https://prove2.me/theorems/d3133c39-a7a3-53ae-8103-8a5950ded2a0
-- title:
--   Smooth Log Sub
-- statement:
--   Definitions and structural lemmas for Smooth Log Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SmoothLogSub.lean

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_9b.hex_d0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviShift
import Definitions.hex_e9.hex_14.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_OneSlot
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
namespace LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P B : Ideal (MRing J)} {e : ℕ}
end LevelTowerAlt.Comparison₂


