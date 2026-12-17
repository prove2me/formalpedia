-- Prove2me | Definitions.hex_3b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapGenericPointEqOfAlgIndependentQuotients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapGenericPointEqOfAlgIndependentQuotients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:15:54.268712+00:00
-- url     : https://prove2.me/theorems/3bff2887-5aac-58bb-a649-ed8a5f4390e6
-- title:
--   Map Generic Point Eq Of Alg Independent Quotients
-- statement:
--   Definitions and structural lemmas for Map Generic Point Eq Of Alg Independent Quotients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapGenericPointEqOfAlgIndependentQuotients.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
namespace GlobalTheory.GenericImage
open scoped GlobalTheory.ProjSpace
end GlobalTheory.GenericImage


