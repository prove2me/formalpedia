-- Prove2me | Definitions.hex_ee.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedLineBundleTrivialOfTorsionGeometricFib
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedLineBundleTrivialOfTorsionGeometricFib
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:59:49.651669+00:00
-- url     : https://prove2.me/theorems/eeda0945-ca35-5748-81b8-bef0e62481d2
-- title:
--   Rigidified Line Bundle Trivial Of Torsion Geometric Fib
-- statement:
--   Definitions and structural lemmas for Rigidified Line Bundle Trivial Of Torsion Geometric Fib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedLineBundleTrivialOfTorsionGeometricFib.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeTwoProjectiveFactors
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KTrivialOfGeometricFibres
import Definitions.hex_5b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjRestrictSnd
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Definitions.hex_cd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTorsionBundleAbelianSchemeSqZeroStatement
import Definitions.hex_1b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLineBundleTrivialBasicOpenOfTrivialFibreStatement
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTrivialityOfNoetherianDescentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic GlobalTheory.AbDual
noncomputable section
namespace GlobalTheory.RigTorsTriv
end GlobalTheory.RigTorsTriv


