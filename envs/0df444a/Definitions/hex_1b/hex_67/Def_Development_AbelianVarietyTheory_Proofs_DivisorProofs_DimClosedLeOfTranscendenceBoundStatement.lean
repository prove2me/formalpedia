-- Prove2me | Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:17:04.080583+00:00
-- url     : https://prove2.me/theorems/1b675ceb-7223-532e-b86a-dcdbe288f43a
-- title:
--   Dim Closed Le Of Transcendence Bound Statement
-- statement:
--   Definitions and structural lemmas for Dim Closed Le Of Transcendence Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosedLeOfTranscendenceBoundStatement.lean

import Mathlib
import Definitions.hex_fd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBound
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


