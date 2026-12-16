-- Prove2me | Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:37:45.204025+00:00
-- url     : https://prove2.me/theorems/f3441fc0-cd21-5ae7-9dbc-de73722ba135
-- title:
--   Exists Charts Normal Projective
-- statement:
--   Definitions and structural lemmas for Exists Charts Normal Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartsNormalProjective.lean

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverLocallyOfFiniteTypeStatement
import Definitions.hex_a3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRatioOnOverlapStatement
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ElementOfDvrTestPointsStatement
import Definitions.hex_80.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenAffineIntegrallyClosedDomainStatement
import Definitions.hex_29.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitOfTestPointEstimateStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel


