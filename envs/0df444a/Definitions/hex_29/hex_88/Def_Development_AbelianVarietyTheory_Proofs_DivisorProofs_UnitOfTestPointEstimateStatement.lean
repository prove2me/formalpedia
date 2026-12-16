-- Prove2me | Definitions.hex_29.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitOfTestPointEstimateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitOfTestPointEstimateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:48:35.04725+00:00
-- url     : https://prove2.me/theorems/2988c1a8-bebb-523d-9ef3-bada7a128680
-- title:
--   Unit Of Test Point Estimate Statement
-- statement:
--   Definitions and structural lemmas for Unit Of Test Point Estimate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitOfTestPointEstimateStatement.lean

import Mathlib
import Definitions.hex_17.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitOfTestPointEstimate
import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHolds
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegralCoeffZeroMulOfAevalInv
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


