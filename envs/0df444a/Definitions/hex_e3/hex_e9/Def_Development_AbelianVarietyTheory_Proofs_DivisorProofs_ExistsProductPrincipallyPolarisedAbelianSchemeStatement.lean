-- Prove2me | Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:29.027829+00:00
-- url     : https://prove2.me/theorems/e3e9d50a-fb2e-596b-9141-dd2f3d694c2c
-- title:
--   Exists Product Principally Polarised Abelian Scheme Statement
-- statement:
--   Definitions and structural lemmas for Exists Product Principally Polarised Abelian Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductPrincipallyPolarisedAbelianSchemeStatement.lean

import Mathlib
import Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianScheme
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd


