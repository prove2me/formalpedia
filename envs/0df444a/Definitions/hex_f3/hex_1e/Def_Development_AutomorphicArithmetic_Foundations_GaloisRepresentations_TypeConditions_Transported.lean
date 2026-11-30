-- Prove2me | Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:27.147216+00:00
-- url     : https://prove2.me/theorems/f31ebb89-ec8e-4cc8-bceb-cff78e8bcddd
-- title:
--   Transported
-- statement:
--   Definitions and structural lemmas for Transported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/Transported.lean

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N
namespace UpperTheory.GalS
open Classical in

def thr {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) : ℕ :=
  if ∃ p : ℕ, p.Prime ∧ w ∈ placesOver E p ∧ (placesOver E p).ncard = Module.finrank ℚ E ∧ (n = 1 ∨ 16 * n ^ 2 < p) then 2 else 1
end UpperTheory.GalS


