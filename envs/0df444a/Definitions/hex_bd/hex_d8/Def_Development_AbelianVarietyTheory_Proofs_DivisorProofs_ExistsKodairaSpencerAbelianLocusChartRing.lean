-- Prove2me | Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAbelianLocusChartRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAbelianLocusChartRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:17.674314+00:00
-- url     : https://prove2.me/theorems/bdd889bb-ba4d-5cc9-8e90-8b92fe8f43b0
-- title:
--   Exists Kodaira Spencer Abelian Locus Chart Ring
-- statement:
--   Definitions and structural lemmas for Exists Kodaira Spencer Abelian Locus Chart Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerAbelianLocusChartRing.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_f2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTripleAbelianLocusProperRelAmpleStatement
import Definitions.hex_39.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAffineOpenAbelianPullbackStatement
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
namespace GlobalTheory.KSAbLocus
end GlobalTheory.KSAbLocus


