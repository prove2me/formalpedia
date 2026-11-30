-- Prove2me | Definitions.hex_05.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XCongPrin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XCongPrin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:55:57.734725+00:00
-- url     : https://prove2.me/theorems/0518cdc2-cd87-4869-8d68-d55096f8ce99
-- title:
--   XCong Prin
-- statement:
--   Definitions and structural lemmas for XCong Prin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/XCongPrin.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_5b.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ThDist
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML.XCP
def Rel {K' k : Type} [Field K'] [NumberField K'] [Field k] (π : 𝓞 K' →+* k) (a : K') (b : k) : Prop :=
  ∃ n d : 𝓞 K', π n ≠ 0 ∧ π d ≠ 0 ∧ a * algebraMap _ K' d = algebraMap _ K' n ∧ b * π d = π n
section
variable {K' k : Type} [Field K'] [NumberField K'] [Field k] {π : 𝓞 K' →+* k}
end
end UpperTheory.V.ML.XCP


