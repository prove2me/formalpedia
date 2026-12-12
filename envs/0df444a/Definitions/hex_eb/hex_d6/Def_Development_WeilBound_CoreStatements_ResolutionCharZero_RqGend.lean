-- Prove2me | Definitions.hex_eb.hex_d6.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_RqGend
-- name    : Development_WeilBound_CoreStatements_ResolutionCharZero_RqGend
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:27:44.215127+00:00
-- url     : https://prove2.me/theorems/ebd64dda-787e-593d-9044-cf4de830c89b
-- title:
--   Rq Gend
-- statement:
--   Definitions and structural lemmas for Rq Gend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/RqGend.lean

import Mathlib
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
import Definitions.hex_27.hex_e9.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResIso
import Definitions.hex_ff.hex_c8.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResSnc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
namespace PositivityTheory.ResPlug.GEndGen
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup FunctorialResolution PositivityTheory.ResPlug.WeightsCompactStabilizer PositivityTheory.ResPlug.FromRes
end PositivityTheory.ResPlug.GEndGen


