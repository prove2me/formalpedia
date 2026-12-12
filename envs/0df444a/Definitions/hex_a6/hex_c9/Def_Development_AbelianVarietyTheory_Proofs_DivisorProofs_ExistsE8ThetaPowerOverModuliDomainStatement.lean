-- Prove2me | Definitions.hex_a6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:27:14.127585+00:00
-- url     : https://prove2.me/theorems/a6c97feb-0f4f-56ff-87f5-9cf1950f99d7
-- title:
--   Exists E8 Theta Power Over Moduli Domain Statement
-- statement:
--   Definitions and structural lemmas for Exists E8 Theta Power Over Moduli Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsE8ThetaPowerOverModuliDomainStatement.lean

import Mathlib
import Definitions.hex_73.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomain
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory


