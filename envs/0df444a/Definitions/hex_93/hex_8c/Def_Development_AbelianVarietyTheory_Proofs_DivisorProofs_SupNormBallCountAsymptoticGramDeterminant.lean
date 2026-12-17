-- Prove2me | Definitions.hex_93.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:24.922702+00:00
-- url     : https://prove2.me/theorems/938c664a-789d-5800-9d57-60b2d9673afa
-- title:
--   Sup Norm Ball Count Asymptotic Gram Determinant
-- statement:
--   Definitions and structural lemmas for Sup Norm Ball Count Asymptotic Gram Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupNormBallCountAsymptoticGramDeterminant.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_69.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMorseSectionsMLAddAUniformStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatioStatement
import Definitions.hex_0e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardSupNormBallLeGramDetStatement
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


