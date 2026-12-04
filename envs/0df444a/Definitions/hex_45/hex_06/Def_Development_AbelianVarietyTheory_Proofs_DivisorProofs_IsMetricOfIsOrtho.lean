-- Prove2me | Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOfIsOrtho
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOfIsOrtho
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:02:27.552191+00:00
-- url     : https://prove2.me/theorems/45060e1a-b8fa-50d4-ba28-772a8909debb
-- title:
--   Is Metric Of Is Ortho
-- statement:
--   Definitions and structural lemmas for Is Metric Of Is Ortho, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMetricOfIsOrtho.lean

import Mathlib
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_17.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CuspFormValueLeSupNormAtOrthonormalFrame
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.OrthoMetric
namespace GlobalTheory.SupFull
end GlobalTheory.SupFull


