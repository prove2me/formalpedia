-- Prove2me | Definitions.hex_f8.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_ConstInt
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_ConstInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T18:19:22.943428+00:00
-- url     : https://prove2.me/theorems/f8f61f80-df20-5da5-b43c-90473ee5f4ae
-- title:
--   Const Int
-- statement:
--   Definitions and structural lemmas for Const Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/ConstInt.lean

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_03.hex_28.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsAdmissibleSmoothingFactorAddIntVector
import Definitions.hex_c8.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_NormalModularTowerTop
import Definitions.hex_aa.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_AlgEquivMemRingOfIntegersModularTowerTop
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_MemRingOfIntegersModularTowerTopOfForallValuatio
import Definitions.hex_f8.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ExistsIsLocallyConstantLiftToGeometricGalois
import Definitions.hex_29.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ValuationSiegelUnitLevelEqOne
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFiStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheoremStatement
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L GlobalTheory.KEdge GlobalTheory.NeedB Polynomial
attribute [local instance] algMdl algPoly algRat
namespace UpperTheory.Kd.L.KummerExtensionIntegrality
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end UpperTheory.Kd.L.KummerExtensionIntegrality


