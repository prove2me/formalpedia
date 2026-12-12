-- Prove2me | Definitions.hex_f4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreChartPointMumfordMultiplierNonzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreChartPointMumfordMultiplierNonzStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:08:52.535414+00:00
-- url     : https://prove2.me/theorems/f473b476-465c-5ad1-b87d-1e9f13a8e887
-- title:
--   Exists Closed Fibre Chart Point Mumford Multiplier Nonz Statement
-- statement:
--   Definitions and structural lemmas for Exists Closed Fibre Chart Point Mumford Multiplier Nonz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedFibreChartPointMumfordMultiplierNonzStatement.lean

import Mathlib
import Definitions.hex_2b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreChartPointMumfordMultiplierNonz
import Mathlib
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartExpOn
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


