-- Prove2me | Definitions.hex_e7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeUnitHasGeneratorWeightOnPreimagesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeUnitHasGeneratorWeightOnPreimagesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:54:54.598612+00:00
-- url     : https://prove2.me/theorems/e760c4c1-5e31-5d80-afcf-4b9dbec7509d
-- title:
--   Gauge Unit Has Generator Weight On Preimages Statement
-- statement:
--   Definitions and structural lemmas for Gauge Unit Has Generator Weight On Preimages Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugeUnitHasGeneratorWeightOnPreimagesStatement.lean

import Mathlib
import Definitions.hex_bf.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeUnitHasGeneratorWeightOnPreimages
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


