-- Prove2me | Definitions.hex_b8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:54:37.215623+00:00
-- url     : https://prove2.me/theorems/b8b1b37f-3091-51d8-b4f6-5ddb8af31630
-- title:
--   Omega Span Statement Statement
-- statement:
--   Definitions and structural lemmas for Omega Span Statement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaSpanStatementStatement.lean

import Mathlib
import Definitions.hex_ce.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT


