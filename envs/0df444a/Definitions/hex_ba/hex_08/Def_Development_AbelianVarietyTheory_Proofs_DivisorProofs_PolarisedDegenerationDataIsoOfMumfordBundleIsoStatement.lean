-- Prove2me | Definitions.hex_ba.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationDataIsoOfMumfordBundleIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationDataIsoOfMumfordBundleIsoStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T21:52:02.320677+00:00
-- url     : https://prove2.me/theorems/ba08a9df-6eca-59e5-972d-2d6a4cfa2ca7
-- title:
--   Polarised Degeneration Data Iso Of Mumford Bundle Iso Statement
-- statement:
--   Definitions and structural lemmas for Polarised Degeneration Data Iso Of Mumford Bundle Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedDegenerationDataIsoOfMumfordBundleIsoStatement.lean

import Mathlib
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationDataIsoOfMumfordBundleIso
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two


