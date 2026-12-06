-- Prove2me | Definitions.hex_5c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChartLineBundleBaseChangeFieldExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChartLineBundleBaseChangeFieldExtensionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:53:58.622681+00:00
-- url     : https://prove2.me/theorems/5cf1eabc-a8a9-5383-8231-4a497b8b2d4d
-- title:
--   Norm Chart Line Bundle Base Change Field Extension Statement
-- statement:
--   Definitions and structural lemmas for Norm Chart Line Bundle Base Change Field Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormChartLineBundleBaseChangeFieldExtensionStatement.lean

import Mathlib
import Definitions.hex_94.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChartLineBundleBaseChangeFieldExtension
import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_3a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjField
attribute [local instance] Over.cartesianMonoidalCategory


