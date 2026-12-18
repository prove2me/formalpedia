-- Prove2me | Definitions.hex_ce.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:40:36.659558+00:00
-- url     : https://prove2.me/theorems/ce45806a-c446-593d-986a-27dd963334db
-- title:
--   Exists Normal Model With Presentation Statement
-- statement:
--   Definitions and structural lemmas for Exists Normal Model With Presentation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelWithPresentationStatement.lean

import Mathlib
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentation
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


