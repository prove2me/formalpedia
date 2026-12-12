-- Prove2me | Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieSequenceExactAbelianSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieSequenceExactAbelianSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:09.041476+00:00
-- url     : https://prove2.me/theorems/858104b2-ef9f-5504-a769-d3b5a3795fed
-- title:
--   Hodge Lie Sequence Exact Abelian Scheme Statement
-- statement:
--   Definitions and structural lemmas for Hodge Lie Sequence Exact Abelian Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLieSequenceExactAbelianSchemeStatement.lean

import Mathlib
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieSequenceExactAbelianScheme
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory


