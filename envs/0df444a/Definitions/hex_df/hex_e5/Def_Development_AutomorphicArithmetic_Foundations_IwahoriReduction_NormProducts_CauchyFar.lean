-- Prove2me | Definitions.hex_df.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CauchyFar
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CauchyFar
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T17:34:20.541136+00:00
-- url     : https://prove2.me/theorems/dfe517aa-0b6a-59f6-821e-d1e833716e14
-- title:
--   Cauchy Far
-- statement:
--   Definitions and structural lemmas for Cauchy Far, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/CauchyFar.lean

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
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
namespace UpperTheory.Kd.K4
section Adic
variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
end Adic
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end UpperTheory.Kd.K4


