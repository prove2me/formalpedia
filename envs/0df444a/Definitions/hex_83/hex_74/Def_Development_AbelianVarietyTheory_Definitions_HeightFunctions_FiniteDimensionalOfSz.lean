-- Prove2me | Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
-- name    : Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:41:56.485402+00:00
-- url     : https://prove2.me/theorems/8374c71b-f08d-45eb-9460-8b9b08479ef1
-- title:
--   Finite Dimensional Of Sz
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Of Sz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/FiniteDimensionalOfSz.lean

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldSize
open NumberField IsDedekindDomain
def Sz (F : IntermediateField ℚ ℂ) (a b : ℝ) : Prop :=
  ∃ _ : FiniteDimensional ℚ F, letI : NumberField F := NumberField.mk
    Real.log (Module.finrank ℚ F) ≤ a ∧ Real.log |((NumberField.discr F : ℤ) : ℝ)| / Module.finrank ℚ F ≤ b
def IsRay {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L] (𝔮 : Ideal (𝓞 K)) : Prop :=
  (∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔮 → GlobalTheory.NT.UnramIn L 𝔭) ∧
  Subgroup.closure {σ : L ≃ₐ[K] L | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔮 ∧ GlobalTheory.NT.IsFrob L 𝔭 σ} = ⊤ ∧
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔮 →
    ((∀ χ : (L ≃ₐ[K] L) →* ℂˣ, GlobalTheory.NT.heckeIdeal L χ I = 1) ↔
      ∃ α β : 𝓞 K, GlobalTheory.NT.RayPair 𝔮 α β ∧ I * Ideal.span {β} = Ideal.span {α})
def weberSet (L : PeriodPair) (n : ℕ) : Set ℂ :=
  insert (L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2))
    {w | ∃ z ∈ L.lattice, z / n ∉ L.lattice ∧ w = L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) * L.weierstrassP (z / n)}
end GlobalTheory.FieldSize


