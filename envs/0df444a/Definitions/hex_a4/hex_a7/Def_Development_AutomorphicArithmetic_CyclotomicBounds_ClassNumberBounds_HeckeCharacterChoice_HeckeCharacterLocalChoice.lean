-- Prove2me | Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_HeckeCharacterLocalChoice
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_HeckeCharacterLocalChoice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:21.892286+00:00
-- url     : https://prove2.me/theorems/a4a77d52-fe5f-54ab-a424-a581076a3c91
-- title:
--   Hecke Character Local Choice
-- statement:
--   Definitions and structural lemmas for Hecke Character Local Choice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/HeckeCharacterLocalChoice.lean

import Definitions.hex_b9.hex_33.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_IsOpenIsIdeleResOne
import Definitions.hex_ec.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_IsAntiHecke
import Definitions.hex_85.hex_04.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_SplitHom
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
import Definitions.hex_b4.hex_2e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_ExtAlg
import Definitions.hex_d9.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDefs
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.Choice
open KStar.IdealValuations
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [IsCMField E] [IsGalois K E]
noncomputable def tameFin (E : Type*) [Field E] [NumberField E] [Algebra K E] {ι : Type*}
    [Fintype ι] {M : ℕ} {g : ι → ℕ} (h : ∀ i, g i ∣ M) (ψ : ∀ i, 𝓞 K →+* ZMod (g i))
    (ω : ∀ i, (ZMod (g i))ˣ →* ℂˣ) : (𝓞 E ⧸ modInt E M)ˣ →* ℂˣ :=
  ∏ i, ∏ᶠ φ ∈ homsOver E (ψ i), (ω i).comp (placeRed (h i) φ)
noncomputable abbrev hfc (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    𝓞 E →+* 𝓞 E :=
  (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
noncomputable def hfPlace {p : ℕ} (hp : p.Prime) (φ : 𝓞 E →+* ZMod p) :
    HeightOneSpectrum (𝓞 E) where
  asIdeal := RingHom.ker φ
  isPrime := by
    have := Fact.mk hp
    exact RingHom.ker_isPrime φ
  ne_bot := by
    intro h
    have h1 : (p : 𝓞 E) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
    rw [h, Ideal.mem_bot] at h1
    exact hp.ne_zero (by exact_mod_cast h1)
end KStar.Choice


