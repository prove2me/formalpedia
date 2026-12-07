-- Prove2me | Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalLiftSectionsOnClosedSubschemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalLiftSectionsOnClosedSubschemeStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:16:49.553747+00:00
-- url     : https://prove2.me/theorems/8d4184fb-0a9a-5598-aea6-c43c83a45935
-- title:
--   Exists Local Lift Sections On Closed Subscheme Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Lift Sections On Closed Subscheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalLiftSectionsOnClosedSubschemeStatement.lean

import Mathlib
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalLiftSectionsOnClosedSubscheme
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory


