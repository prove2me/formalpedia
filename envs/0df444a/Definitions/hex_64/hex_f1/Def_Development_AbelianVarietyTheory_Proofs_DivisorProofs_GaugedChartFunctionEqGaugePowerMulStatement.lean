-- Prove2me | Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugedChartFunctionEqGaugePowerMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugedChartFunctionEqGaugePowerMulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:52:29.024014+00:00
-- url     : https://prove2.me/theorems/64f1dbba-9965-52cc-b7da-48b44dfdcbdd
-- title:
--   Gauged Chart Function Eq Gauge Power Mul Statement
-- statement:
--   Definitions and structural lemmas for Gauged Chart Function Eq Gauge Power Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugedChartFunctionEqGaugePowerMulStatement.lean

import Mathlib
import Definitions.hex_0c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugedChartFunctionEqGaugePowerMul
import Definitions.hex_78.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatGaugeCoverOpenLeHeatOperatorOpen
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Definitions.hex_68.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatOperatorGluedPullbackBundlePower
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_77.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


