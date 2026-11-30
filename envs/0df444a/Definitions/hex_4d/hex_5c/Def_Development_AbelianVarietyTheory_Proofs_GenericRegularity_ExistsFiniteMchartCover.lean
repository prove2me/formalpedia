-- Prove2me | Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:18:40.948363+00:00
-- url     : https://prove2.me/theorems/4d5c7190-0444-575e-9032-cd4ffee54091
-- title:
--   Exists Finite Mchart Cover
-- statement:
--   Definitions and structural lemmas for Exists Finite Mchart Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFiniteMchartCover.lean

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
namespace GlobalTheory.Reg
end GlobalTheory.Reg


