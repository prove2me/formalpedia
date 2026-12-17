-- Prove2me | Definitions.hex_83.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirEqZeroOfConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirEqZeroOfConst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:48:56.43729+00:00
-- url     : https://prove2.me/theorems/8341d349-2e1f-5a86-b6ba-effbc12a41b8
-- title:
--   Dir Eq Zero Of Const
-- statement:
--   Definitions and structural lemmas for Dir Eq Zero Of Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirEqZeroOfConst.lean

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_fa.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupPullbackAbelianSchemeDualNumberEqStatement
import Definitions.hex_be.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackLineBundleAutomorphismEqConstStatement
import Definitions.hex_bb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitEqOfGermEqStatement
import Definitions.hex_8e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndepIntBilinFormCharZeroCombinationEqZeroStatement
import Definitions.hex_b3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialBoundaryFamilyParamNeZeroStatement
import Definitions.hex_49.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPartOfPeriodTauMonomialStatement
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
namespace GlobalTheory.ConstPointCone
end GlobalTheory.ConstPointCone


