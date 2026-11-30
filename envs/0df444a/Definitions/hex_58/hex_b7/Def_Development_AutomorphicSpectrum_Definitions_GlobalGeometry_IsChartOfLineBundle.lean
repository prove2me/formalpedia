-- Prove2me | Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:59:44.931796+00:00
-- url     : https://prove2.me/theorems/58b7923a-e4d4-44ea-9fb6-2862a39944b4
-- title:
--   Is Chart Of Line Bundle
-- statement:
--   Definitions and structural lemmas for Is Chart Of Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
def frameLat (ξ : Spec (CommRingCat.of Ω) ⟶ X) {r : ℕ} (b : Fin r → E) : Lat ξ E :=
  fun p => Submodule.span (regAt ξ p) (Set.range b)
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
section Deg
variable {K : Type} [Fintype K] {ι : K → Type}
def seg (y : (Σ k, ι k) → Ω) : ((k : K) → ι k) → Ω := fun c' => ∏ k, y ⟨k, c' k⟩
end Deg
section Pull
variable {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
end Pull
section Int
def ξZ : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))
def two : PrimeSpectrum ℤ := ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two⟩
theorem gen_spec (q : PrimeSpectrum ℤ) : genPt ξZ ⤳ (q : Spec (CommRingCat.of ℤ)) := by
  have : PrimeSpectrum.asIdeal (R := ℤ) (genPt ξZ) ≤ q.asIdeal := by
    intro n hn
    have h1 : (n : ℚ) ∈ IsLocalRing.maximalIdeal ℚ := hn
    have : n = 0 := by simpa [IsLocalRing.maximalIdeal_eq_bot] using h1
    rw [this]; exact zero_mem _
  exact (PrimeSpectrum.le_iff_specializes (R := ℤ) _ _).1 this
def pt2 : Cpt ξZ := ⟨two, gen_spec two⟩
end Int
end GlobalTheory.CompanionTheory.Ar.LatModel


