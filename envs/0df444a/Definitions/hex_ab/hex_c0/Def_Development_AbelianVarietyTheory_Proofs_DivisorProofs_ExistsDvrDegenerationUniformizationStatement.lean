-- Prove2me | Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformizationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformizationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:04:43.398677+00:00
-- url     : https://prove2.me/theorems/abc02557-3cae-50cd-80ce-add942146cbc
-- title:
--   Exists Dvr Degeneration Uniformization Statement
-- statement:
--   Definitions and structural lemmas for Exists Dvr Degeneration Uniformization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrDegenerationUniformizationStatement.lean

import Mathlib
import Definitions.hex_2f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformization
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj


