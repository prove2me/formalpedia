-- Prove2me | Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipallyPolarisedPowerUnimodularFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipallyPolarisedPowerUnimodularFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:01:29.455056+00:00
-- url     : https://prove2.me/theorems/d79de98c-744c-54b8-984c-d179f53e6638
-- title:
--   Exists Principally Polarised Power Unimodular Form Statement
-- statement:
--   Definitions and structural lemmas for Exists Principally Polarised Power Unimodular Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrincipallyPolarisedPowerUnimodularFormStatement.lean

import Mathlib
import Definitions.hex_b0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipallyPolarisedPowerUnimodularForm
import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum


