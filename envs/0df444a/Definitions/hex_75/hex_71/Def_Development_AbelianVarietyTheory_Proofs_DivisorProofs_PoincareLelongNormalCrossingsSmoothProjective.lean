-- Prove2me | Definitions.hex_75.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLelongNormalCrossingsSmoothProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLelongNormalCrossingsSmoothProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:14.734161+00:00
-- url     : https://prove2.me/theorems/7571474d-7493-500b-9017-a5bbf91e2d89
-- title:
--   Poincare Lelong Normal Crossings Smooth Projective
-- statement:
--   Definitions and structural lemmas for Poincare Lelong Normal Crossings Smooth Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareLelongNormalCrossingsSmoothProjective.lean

import Mathlib
import Definitions.hex_7e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSncComponentClosureCharZeroStatement
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAnalyticSNCOfAlgebraicSNCSectionStatement
import Definitions.hex_11.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothWeightedLineBundleLogSectionNormProperties
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableLogNormSectionMixedChernFormsStatement
import Definitions.hex_bc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernIntegralEqMongeAmpereIntegralCompactStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncClosedEqIUnionClosureCodimOnePointsStatement
import Definitions.hex_06.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSubAtlasSmoothClosedSubschemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
namespace GlobalTheory.Mix.PLSnc
end GlobalTheory.Mix.PLSnc


