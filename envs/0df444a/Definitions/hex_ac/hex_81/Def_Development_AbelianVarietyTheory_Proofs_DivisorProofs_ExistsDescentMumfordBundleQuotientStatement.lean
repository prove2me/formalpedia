-- Prove2me | Definitions.hex_ac.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMumfordBundleQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMumfordBundleQuotientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:25:22.92402+00:00
-- url     : https://prove2.me/theorems/ac81490e-e700-5101-beef-5a67895526f5
-- title:
--   Exists Descent Mumford Bundle Quotient Statement
-- statement:
--   Definitions and structural lemmas for Exists Descent Mumford Bundle Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentMumfordBundleQuotientStatement.lean

import Mathlib
import Definitions.hex_6e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMumfordBundleQuotient
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


