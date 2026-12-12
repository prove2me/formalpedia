-- Prove2me | Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
-- name    : Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:15:58.129602+00:00
-- url     : https://prove2.me/theorems/75950452-4df9-5be0-9c18-b4956045c0d0
-- title:
--   Principalisation Closed
-- statement:
--   Definitions and structural lemmas for Principalisation Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/PrincipalisationClosed.lean

import Mathlib
import Definitions.hex_28.hex_0b.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroOfBoundary
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PrincipalisationOfCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup GlobalTheory.CompanionTheory.Hypotheses₂.ResKSide GlobalTheory.CompanionTheory.Hypotheses₂.CentreOver
end PositivityTheory.ResPlug.WeightsCompactStabilizer


