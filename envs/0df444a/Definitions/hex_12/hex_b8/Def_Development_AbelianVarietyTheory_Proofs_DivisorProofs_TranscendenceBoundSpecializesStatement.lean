-- Prove2me | Definitions.hex_12.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:29:13.022796+00:00
-- url     : https://prove2.me/theorems/12b852ae-aa34-5bc0-a1b3-c78b46bc8643
-- title:
--   Transcendence Bound Specializes Statement
-- statement:
--   Definitions and structural lemmas for Transcendence Bound Specializes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBoundSpecializesStatement.lean

import Mathlib
import Definitions.hex_cf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializes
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


