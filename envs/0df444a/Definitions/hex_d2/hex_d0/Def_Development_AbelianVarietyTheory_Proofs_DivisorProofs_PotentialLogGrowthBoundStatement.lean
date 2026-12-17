-- Prove2me | Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:56:07.719826+00:00
-- url     : https://prove2.me/theorems/d2d09cec-f52f-5e67-998c-0397bb459f73
-- title:
--   Potential Log Growth Bound Statement
-- statement:
--   Definitions and structural lemmas for Potential Log Growth Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialLogGrowthBoundStatement.lean

import Mathlib
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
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


