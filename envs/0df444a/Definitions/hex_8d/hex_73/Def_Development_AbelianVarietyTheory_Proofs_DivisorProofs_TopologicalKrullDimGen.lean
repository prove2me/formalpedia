-- Prove2me | Definitions.hex_8d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:39:01.453475+00:00
-- url     : https://prove2.me/theorems/8d730b35-2b48-516c-876f-5e44ebd06f61
-- title:
--   Topological Krull Dim Gen
-- statement:
--   Definitions and structural lemmas for Topological Krull Dim Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopologicalKrullDimGen.lean

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
namespace GlobalTheory.Vert.Model
end GlobalTheory.Vert.Model


