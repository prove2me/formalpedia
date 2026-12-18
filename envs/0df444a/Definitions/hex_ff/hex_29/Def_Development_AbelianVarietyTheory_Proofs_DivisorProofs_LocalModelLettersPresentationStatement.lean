-- Prove2me | Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:39:12.069276+00:00
-- url     : https://prove2.me/theorems/ff299e14-c77c-57cf-b682-e58ec9d7df0d
-- title:
--   Local Model Letters Presentation Statement
-- statement:
--   Definitions and structural lemmas for Local Model Letters Presentation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelLettersPresentationStatement.lean

import Mathlib
import Definitions.hex_04.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentation
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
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
open GlobalTheory


