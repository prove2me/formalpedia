-- Prove2me | Definitions.hex_b8.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_TraceHeckeCongruenceVanish
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_TraceHeckeCongruenceVanish
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T19:01:13.524317+00:00
-- url     : https://prove2.me/theorems/b85b599c-17ba-53ac-a5a0-bfe3c60bd605
-- title:
--   Trace Hecke Congruence Vanish
-- statement:
--   Definitions and structural lemmas for Trace Hecke Congruence Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/TraceHeckeCongruenceVanish.lean

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_88.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_GamMono
import Definitions.hex_c5.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_EvalSmulCong
import Definitions.hex_2f.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_SlFixPoly
import Definitions.hex_78.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_NegOneNot
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
namespace UpperTheory.Kd.K4.LiftH
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end UpperTheory.Kd.K4.LiftH


