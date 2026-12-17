-- Prove2me | Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:38:23.25717+00:00
-- url     : https://prove2.me/theorems/edf84fb2-44c4-58e8-ad0b-80bfd5fbe428
-- title:
--   Exists Datum Field Containment Statement
-- statement:
--   Definitions and structural lemmas for Exists Datum Field Containment Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumFieldContainmentStatement.lean

import Mathlib
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainment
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


