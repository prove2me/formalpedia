-- Prove2me | Definitions.hex_f1.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExtVanSectionHasCuspFormMatch
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExtVanSectionHasCuspFormMatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:03:42.817826+00:00
-- url     : https://prove2.me/theorems/f15a2026-3f9d-597c-9710-c087ff4ebf5b
-- title:
--   Ext Van Section Has Cusp Form Match
-- statement:
--   Definitions and structural lemmas for Ext Van Section Has Cusp Form Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExtVanSectionHasCuspFormMatch.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_50.hex_1f.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CuspFormExtensionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical


