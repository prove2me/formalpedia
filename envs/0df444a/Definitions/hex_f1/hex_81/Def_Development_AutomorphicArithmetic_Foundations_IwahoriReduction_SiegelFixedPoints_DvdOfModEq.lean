-- Prove2me | Definitions.hex_f1.hex_81.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_DvdOfModEq
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_DvdOfModEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T17:23:32.063296+00:00
-- url     : https://prove2.me/theorems/f1814a46-55ea-5af3-a44c-e84bab7ec44f
-- title:
--   Dvd Of Mod Eq
-- statement:
--   Definitions and structural lemmas for Dvd Of Mod Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/DvdOfModEq.lean

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
namespace UpperTheory.Kd.L
section Series
variable {K : Type} [Field K] [CharZero K]
end Series
section Root
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [CharZero Ω]
end Root
end UpperTheory.Kd.L


