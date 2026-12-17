-- Prove2me | Definitions.hex_8b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalDerivationLiftingPrincipalPolarizationEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalDerivationLiftingPrincipalPolarizationEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:04:42.907414+00:00
-- url     : https://prove2.me/theorems/8b135895-7277-5629-a147-cff4c570ed88
-- title:
--   Vertical Derivation Lifting Principal Polarization Eq
-- statement:
--   Definitions and structural lemmas for Vertical Derivation Lifting Principal Polarization Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalDerivationLiftingPrincipalPolarizationEq.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnK
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVInterior
import Definitions.hex_b0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechOneCoboundaryOfRefinementStatement
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_3d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModel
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatConn.Vert
open GlobalTheory.KS
end GlobalTheory.HeatConn.Vert


