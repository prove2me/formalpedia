-- Prove2me | Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadWeightLineNefStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadWeightLineNefStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:54:25.635907+00:00
-- url     : https://prove2.me/theorems/b1574bda-8519-50f4-aa41-d8999b366097
-- title:
--   Head Weight Line Nef Statement
-- statement:
--   Definitions and structural lemmas for Head Weight Line Nef Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadWeightLineNefStatement.lean

import Mathlib
import Definitions.hex_72.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadWeightLineNef
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_f0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLastAddGaps
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi)
open GlobalTheory.HSApp


