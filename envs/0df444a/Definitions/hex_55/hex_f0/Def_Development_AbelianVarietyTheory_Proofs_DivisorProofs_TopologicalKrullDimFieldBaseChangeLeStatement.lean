-- Prove2me | Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:49:21.633724+00:00
-- url     : https://prove2.me/theorems/55f0be58-13f0-5956-81ba-e885b6bd4658
-- title:
--   Topological Krull Dim Field Base Change Le Statement
-- statement:
--   Definitions and structural lemmas for Topological Krull Dim Field Base Change Le Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopologicalKrullDimFieldBaseChangeLeStatement.lean

import Mathlib
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLe
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct


