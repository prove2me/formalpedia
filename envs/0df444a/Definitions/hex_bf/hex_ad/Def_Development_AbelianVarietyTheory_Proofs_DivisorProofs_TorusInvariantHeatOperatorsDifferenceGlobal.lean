-- Prove2me | Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorsDifferenceGlobal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorsDifferenceGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:09:00.931484+00:00
-- url     : https://prove2.me/theorems/bfadb316-6eb8-56ab-a49c-4c1fabfe9f50
-- title:
--   Torus Invariant Heat Operators Difference Global
-- statement:
--   Definitions and structural lemmas for Torus Invariant Heat Operators Difference Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusInvariantHeatOperatorsDifferenceGlobal.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_76.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftsSubEqSumInvariantFieldsStatement
import Definitions.hex_dc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudExtensionInvariantFieldCoeffsUniqueStatement
import Definitions.hex_55.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudWeightZeroCompatibleFunctionsEqBaseConstaStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFieldCombKillsWeightZeroOfCoboundaryStatement
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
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
namespace GlobalTheory.HeatUniqGlob
open GlobalTheory.HeatGlue GlobalTheory.KS
end GlobalTheory.HeatUniqGlob
namespace GlobalTheory.HeatUniqGlob
open GlobalTheory.HeatGlue GlobalTheory.KS
end GlobalTheory.HeatUniqGlob
namespace GlobalTheory.HeatUniqGlob
open GlobalTheory.HeatGlue GlobalTheory.KS
end GlobalTheory.HeatUniqGlob


