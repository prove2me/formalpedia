-- Prove2me | Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:01.206248+00:00
-- url     : https://prove2.me/theorems/517f1f10-7816-53bc-ab1a-730227bd0dfc
-- title:
--   Indep Of Span
-- statement:
--   Definitions and structural lemmas for Indep Of Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IndepOfSpan.lean

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.MC
open Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
section Cnt
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
def sumAt {r : ℕ} (e : Fin r → ℤ → E) (j : ℤ) : (Fin r → LL) →ₗ[LL] E :=
  ∑ m, (LinearMap.proj m : (Fin r → LL) →ₗ[LL] LL).smulRight (e m j)
def Ub {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) (j : ℤ) :
    Submodule LL (Fin r → LL) :=
  ⨅ (i : ℤ) (_ : i < j), (Fil (-i + 1)).comap (sumAt e i)
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
end Cnt
end Formalism.MainNotions.N.Pv.LocalLengthBound.MC


