-- Prove2me | Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:09:10.168674+00:00
-- url     : https://prove2.me/theorems/30beaaf6-50b8-5d2e-9638-3471f1297687
-- title:
--   NCField
-- statement:
--   Definitions and structural lemmas for NCField, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace KStar.Choice
noncomputable def rootNu (E : Type*) [Field E] [NumberField E] (l : ℕ) : ℕ :=
  padicValNat l (Units.torsionOrder E)
noncomputable def rootDeg (E : Type*) [Field E] (l : ℕ) : ℕ :=
  Module.finrank E (CyclotomicField l E)
def RamLE (E : Type*) [Field E] [NumberField E] (l e : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P.LiesOver (Ideal.span {(l : ℤ)}) ∧ P.ramificationIdx ℤ ≤ e
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
end KStar.Choice


