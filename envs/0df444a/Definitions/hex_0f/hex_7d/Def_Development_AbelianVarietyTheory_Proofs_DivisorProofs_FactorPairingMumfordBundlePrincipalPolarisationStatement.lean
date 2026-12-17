-- Prove2me | Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingMumfordBundlePrincipalPolarisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingMumfordBundlePrincipalPolarisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:24:35.846368+00:00
-- url     : https://prove2.me/theorems/0f7dfc1c-aa2f-5740-850f-ada5a61c166d
-- title:
--   Factor Pairing Mumford Bundle Principal Polarisation Statement
-- statement:
--   Definitions and structural lemmas for Factor Pairing Mumford Bundle Principal Polarisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPairingMumfordBundlePrincipalPolarisationStatement.lean

import Mathlib
import Definitions.hex_a6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingMumfordBundlePrincipalPolarisation
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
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


