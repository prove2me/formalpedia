-- Prove2me | Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerPullbackSemiAbelianMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerPullbackSemiAbelianMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:16:29.590108+00:00
-- url     : https://prove2.me/theorems/76e5b13c-d198-5bd2-b516-e6e6ae9735f4
-- title:
--   Cech Kodaira Spencer Pullback Semi Abelian Map
-- statement:
--   Definitions and structural lemmas for Cech Kodaira Spencer Pullback Semi Abelian Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechKodairaSpencerPullbackSemiAbelianMap.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTranslateLiftsSemiAbelianTripleMapStatement
import Definitions.hex_55.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldPullbackBaseChangeDerivationStatement
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerOfCohomologousCocycleStatement
import Definitions.hex_c4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreProductAffineOpenClosureLegsEqTopStatement
import Definitions.hex_8b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecAppLETopEq
import Definitions.hex_f1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfIsTranslate
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionEqBasePoint
import Definitions.hex_c5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeformationChartPointSpecMap
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffine
import Definitions.hex_14.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDerivationsEqZeroKillingBothFactorsStatement
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsoOntoPullbackIntertwinesTransitionsStatement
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
namespace GlobalTheory.KSBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.KSBaseChange
namespace GlobalTheory.KSBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.KSBaseChange
namespace GlobalTheory.KSBaseChange
end GlobalTheory.KSBaseChange


