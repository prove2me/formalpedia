-- Prove2me | Definitions.hex_b8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspOfIntegralAll
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspOfIntegralAll
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:57.95527+00:00
-- url     : https://prove2.me/theorems/b8bb5ac4-9381-5487-8fa9-9e84cc5764a1
-- title:
--   Exists Cusp Of Integral All
-- statement:
--   Definitions and structural lemmas for Exists Cusp Of Integral All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsCuspOfIntegralAll.lean

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_be.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHoldStatement
import Definitions.hex_40.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModularSectionOfIntegralGenericValueStatement
import Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCuspFormOfIntegralOverDominantWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
namespace GlobalTheory.Reg
end GlobalTheory.Reg


