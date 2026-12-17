-- Prove2me | Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorPolynomialDefect
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorPolynomialDefect
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:40.307063+00:00
-- url     : https://prove2.me/theorems/84e87b97-e5ed-555a-90c6-0b0321242834
-- title:
--   Exists Torus Invariant Heat Operator Polynomial Defect
-- statement:
--   Definitions and structural lemmas for Exists Torus Invariant Heat Operator Polynomial Defect, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantHeatOperatorPolynomialDefect.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionMatrixInvariantBasisStatement
import Definitions.hex_b3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightZeroCocycleEqLogDerivativeCombAddCobStatement
import Definitions.hex_d3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelatStatement
import Definitions.hex_f0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialDefectHeatOperatorMonomialStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatEx
end GlobalTheory.HeatEx


