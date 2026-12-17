-- Prove2me | Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionMatrixInvariantBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionMatrixInvariantBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:13.756782+00:00
-- url     : https://prove2.me/theorems/dd987de7-45d4-58a4-b0d6-5f525195c277
-- title:
--   Exists Connection Matrix Invariant Basis
-- statement:
--   Definitions and structural lemmas for Exists Connection Matrix Invariant Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectionMatrixInvariantBasis.lean

import Mathlib
import Definitions.hex_b3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightZeroCocycleEqLogDerivativeCombAddCobStatement
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantDerivationLiftsRaynaudCoverStatement
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceInvariantLiftsIsWeightZeroCechCocycleStatement
import Definitions.hex_59.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombinationStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricKodairaSpencerInvariantLiftsStatement
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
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
namespace GlobalTheory.HeatInvLift
end GlobalTheory.HeatInvLift
open GlobalTheory.HeatInvLift
namespace GlobalTheory.HeatInvLift
end GlobalTheory.HeatInvLift


