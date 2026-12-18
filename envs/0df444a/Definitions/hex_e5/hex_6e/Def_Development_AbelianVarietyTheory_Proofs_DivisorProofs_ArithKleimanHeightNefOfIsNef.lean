-- Prove2me | Definitions.hex_e5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanHeightNefOfIsNef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanHeightNefOfIsNef
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:35:00.92351+00:00
-- url     : https://prove2.me/theorems/e56ef9e0-d456-5df0-a07d-cef153a20d1d
-- title:
--   Arith Kleiman Height Nef Of Is Nef
-- statement:
--   Definitions and structural lemmas for Arith Kleiman Height Nef Of Is Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithKleimanHeightNefOfIsNef.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_7d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanSelfIntersectionNonnegStatement
import Definitions.hex_97.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightNonnegVerticalOfNefOnFibresStatement
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLineBundleIsNefPullbackStatement
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbient
import Definitions.hex_f6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAddPointClosureDimEqDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
namespace GlobalTheory.KleimanNef
end GlobalTheory.KleimanNef


