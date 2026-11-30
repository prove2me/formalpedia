-- Prove2me | Definitions.hex_d9.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDefs
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:51.927739+00:00
-- url     : https://prove2.me/theorems/d991f7f3-1f74-5d67-9799-a09aeddf7206
-- title:
--   Field Defs
-- statement:
--   Definitions and structural lemmas for Field Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/FieldDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open NumberField
open scoped Pointwise
noncomputable def vdField (E : Type*) [Field E] [NumberField E] (p : ℕ) : ℚ :=
  (padicValInt p (discr E) : ℚ) / (Module.finrank ℚ E : ℚ)
noncomputable def vdAt {E : Type*} [Field E] [NumberField E] (P : Ideal (𝓞 E)) : ℚ :=
  (multiplicity P (differentIdeal ℤ (𝓞 E)) : ℚ) / (P.ramificationIdx ℤ : ℚ)
def SplitsIn (p : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K
noncomputable def conjIdeal {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (I : Ideal (𝓞 E)) : Ideal (𝓞 E) :=
  I.map (IsCMField.ringOfIntegersComplexConj E)
end KStar.Ram


