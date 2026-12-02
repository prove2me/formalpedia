-- Prove2me | Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCuspFormOfIntegralOverDominantWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCuspFormOfIntegralOverDominantWeightStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:19:53.492987+00:00
-- url     : https://prove2.me/theorems/e373c33e-5fa1-5b29-ac65-af48a3da4f29
-- title:
--   Is Cusp Form Of Integral Over Dominant Weight Statement
-- statement:
--   Definitions and structural lemmas for Is Cusp Form Of Integral Over Dominant Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/IsCuspFormOfIntegralOverDominantWeightStatement.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCuspFormOfIntegralOverDominantWeight
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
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


