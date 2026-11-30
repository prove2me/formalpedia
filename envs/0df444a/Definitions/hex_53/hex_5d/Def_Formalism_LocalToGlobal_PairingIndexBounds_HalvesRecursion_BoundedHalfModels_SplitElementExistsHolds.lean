-- Prove2me | Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:54:48.81174+00:00
-- url     : https://prove2.me/theorems/535dbf3a-e5a2-5098-8392-55b72d1b2f84
-- title:
--   Split Element Exists Holds
-- statement:
--   Definitions and structural lemmas for Split Element Exists Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/SplitElementExistsHolds.lean

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_40.Thm_P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
namespace Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
def GenSplit : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (m n : Type) (I : Ideal R) (π πb : R) (n₀ : ℕ) (ι : Type) (Y₀ : Submodule R (Matrix m n K))
    (Y : ι → Submodule R (Matrix m n K)),
    π ≠ 0 → πb ≠ 0 → IsCoprime π πb →
    (∀ i, ∀ y ∈ Y₀, (π * πb) ^ n₀ • y ∈ Y i) → (∀ i, ∀ y ∈ Y i, (π * πb) ^ n₀ • y ∈ Y₀) →
    ∀ i,
      let u : K := (algebraMap R K πb / algebraMap R K π) ^ n₀
      let MA := I • sMod u Y₀
      let MB := I • sMod u⁻¹ Y₀
      (∀ y ∈ I • Y i, ∃ a ∈ I • Y i ⊓ MA, ∃ b ∈ I • Y i ⊓ MB, y = a + b) ∧
      (∀ a ∈ MA, ∀ b ∈ MB, a + b ∈ I • Y i → a ∈ I • Y i)
def RecSplitElt : Prop :=
  ∀ (D : D7) (a : 𝓞 D.host.E), a ≠ 0 → (∀ Q : HeightOneSpectrum (𝓞 D.host.E), a ∈ Q.asIdeal → SplitP D Q) →
    ∃ π : 𝓞 D.host.E, π ≠ 0 ∧ IsCoprime π (cO D π) ∧ ∃ j : ℕ, a ∣ (π * cO D π) ^ j
theorem cO_cO (D : D7) (x : 𝓞 D.host.E) : cO D (cO D x) = x := Subtype.ext (conj_conj' D (x : D.host.E))
def cQ (D : D7) (Q : HeightOneSpectrum (𝓞 D.host.E)) : HeightOneSpectrum (𝓞 D.host.E) where
  asIdeal := Q.asIdeal.comap (cO D)
  isPrime := Ideal.IsPrime.comap _
  ne_bot := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
    intro h
    have : cO D x ∈ Q.asIdeal.comap (cO D) := by rw [Ideal.mem_comap, cO_cO]; exact hx
    rw [h, Ideal.mem_bot] at this
    apply hx0
    rw [← cO_cO D x, this, map_zero]
end Formalism.L2.PairingIndexBounds.Rec


