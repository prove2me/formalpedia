-- Prove2me | Definitions.hex_83.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanSelfIntersectionNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanSelfIntersectionNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T07:28:26.349256+00:00
-- url     : https://prove2.me/theorems/838098ba-5f12-596b-a4b8-866a3df8fcbd
-- title:
--   Arith Kleiman Self Intersection Nonneg
-- statement:
--   Definitions and structural lemmas for Arith Kleiman Self Intersection Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithKleimanSelfIntersectionNonneg.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleNefHermitianSmallSection
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefPow
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoSelfIntersectionPowTensorDivPow
import Definitions.hex_ad.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorOfNefFibresAmpleStatement
import Definitions.hex_05.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGenericPointNonnegAmpleSemiPositiveStatement
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleIsNefTensStatement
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
namespace GlobalTheory.KleimanStep
end GlobalTheory.KleimanStep


