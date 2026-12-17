-- Prove2me | Definitions.hex_6f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFieldCoefficientsOfLinearVectorFi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFieldCoefficientsOfLinearVectorFi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:54:49.364293+00:00
-- url     : https://prove2.me/theorems/6f6bce59-fec5-5230-8163-cd532dff740b
-- title:
--   Exists Invariant Field Coefficients Of Linear Vector Fi
-- statement:
--   Definitions and structural lemmas for Exists Invariant Field Coefficients Of Linear Vector Fi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFieldCoefficientsOfLinearVectorFi.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TvELeft
import Definitions.hex_3a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasisStatement
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueAtInvariantFieldTranslateSqZeroStatement
import Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpenStatement
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldCoeffsGluedFromAffineOpensStatement
import Theorems.hex_2a.hex_37.Thm_GlobalTheory_KS_Cocycle_rsT_add
import Theorems.hex_34.hex_a2.Thm_GlobalTheory_KS_Square_rsT_add
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_KS_Square_rsT_mul
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_KS_rsT_add
import Theorems.hex_fd.hex_bd.Thm_GlobalTheory_KS_rsT_mul
import Theorems.hex_cd.hex_1d.Thm_GlobalTheory_KS_rsT_zero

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
noncomputable section
namespace GlobalTheory.VertCoeffRing
open GlobalTheory.TangentOrigin
open GlobalTheory.KS (rsT_add rsT_mul rsT_zero)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
end GlobalTheory.VertCoeffRing


