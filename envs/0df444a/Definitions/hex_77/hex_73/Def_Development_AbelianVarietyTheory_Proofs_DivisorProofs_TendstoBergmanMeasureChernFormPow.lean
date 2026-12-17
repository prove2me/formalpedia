-- Prove2me | Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoBergmanMeasureChernFormPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoBergmanMeasureChernFormPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:32:08.575848+00:00
-- url     : https://prove2.me/theorems/7773f77d-3bd9-5a93-9e15-09349c09a492
-- title:
--   Tendsto Bergman Measure Chern Form Pow
-- statement:
--   Definitions and structural lemmas for Tendsto Bergman Measure Chern Form Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoBergmanMeasureChernFormPow.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BergmanFunctionTotalMassExtremalStatement
import Definitions.hex_60.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsFinsumIntegralWeightSubLe
import Definitions.hex_44.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVolumeDensityFiniteIsOpenPosStatement
import Definitions.hex_f6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefL2LeSupOfLinIndepStatement
import Definitions.hex_69.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMorseSectionsMLAddAUniformStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatioStatement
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
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


