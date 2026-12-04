-- Prove2me | Definitions.hex_36.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDegreeOfEulerChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDegreeOfEulerChar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:59:32.656615+00:00
-- url     : https://prove2.me/theorems/36d42b1d-683c-5e8f-8b94-a8830e30b363
-- title:
--   Second Chern Degree Of Euler Char
-- statement:
--   Definitions and structural lemmas for Second Chern Degree Of Euler Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDegreeOfEulerChar.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
namespace GlobalTheory.Div.TwistConst
end GlobalTheory.Div.TwistConst


