-- Prove2me | Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimension
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:03:31.552109+00:00
-- url     : https://prove2.me/theorems/4101fd8c-8abd-530e-807b-d17131a4405e
-- title:
--   Chart Smooth Relative Dimension
-- statement:
--   Definitions and structural lemmas for Chart Smooth Relative Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartSmoothRelativeDimension.lean

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_f4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRelativeDimOfTrdegStatement
import Definitions.hex_c3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegGenericStatement
import Definitions.hex_59.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
namespace GlobalTheory.LocM.FullFlagDim
end GlobalTheory.LocM.FullFlagDim


