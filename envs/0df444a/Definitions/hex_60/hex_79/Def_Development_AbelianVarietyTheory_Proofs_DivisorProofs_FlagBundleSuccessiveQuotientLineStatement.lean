-- Prove2me | Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveQuotientLineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveQuotientLineStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:33:27.100557+00:00
-- url     : https://prove2.me/theorems/6079c23d-90ba-5f69-9d8e-882289eb2db2
-- title:
--   Flag Bundle Successive Quotient Line Statement
-- statement:
--   Definitions and structural lemmas for Flag Bundle Successive Quotient Line Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleSuccessiveQuotientLineStatement.lean

import Mathlib
import Definitions.hex_93.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveQuotientLine
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical


