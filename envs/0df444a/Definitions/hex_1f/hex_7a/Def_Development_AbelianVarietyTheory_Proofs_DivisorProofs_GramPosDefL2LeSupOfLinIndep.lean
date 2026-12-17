-- Prove2me | Definitions.hex_1f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefL2LeSupOfLinIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefL2LeSupOfLinIndep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:03.389647+00:00
-- url     : https://prove2.me/theorems/1f7a306e-173d-5179-a11e-d00c7781f9a6
-- title:
--   Gram Pos Def L2 Le Sup Of Lin Indep
-- statement:
--   Definitions and structural lemmas for Gram Pos Def L2 Le Sup Of Lin Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramPosDefL2LeSupOfLinIndep.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSum
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefOfL2DefiniteStatement
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHermSectionValueMulConjAndNormBoundedStatement
import Definitions.hex_44.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVolumeDensityFiniteIsOpenPosStatement
import Definitions.hex_59.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexSectionValuesOfIntStatement
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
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
open scoped ComplexOrder
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


