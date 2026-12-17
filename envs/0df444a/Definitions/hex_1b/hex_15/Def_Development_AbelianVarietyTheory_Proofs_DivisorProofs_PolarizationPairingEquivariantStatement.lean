-- Prove2me | Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPairingEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPairingEquivariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:07:07.042782+00:00
-- url     : https://prove2.me/theorems/1b150747-3986-5ae5-aaa4-b04283d6fcc5
-- title:
--   Polarization Pairing Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Polarization Pairing Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationPairingEquivariantStatement.lean

import Mathlib
import Definitions.hex_72.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPairingEquivariant
import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


