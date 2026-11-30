-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.power_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:11.034548+00:00
-- url     : https://prove2.me/submissions/4c443ef0-36c4-4446-aa70-48c502b96a1f

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {R : Subring Ω} {A s g : Ω} (hA : A ∈ R) (hs0 : s ≠ 0) (hs : s⁻¹ ∈ R) {N M : ℕ} (hNM : N ≤ M)
    (hm : (A * s) ^ N * g ∈ R) : A ^ M * g ∈ R := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have : A ^ (N + e) * g = A ^ e * (s⁻¹ ^ N * ((A * s) ^ N * g)) := by
    rw [pow_add, mul_pow, inv_pow]
    field_simp
  rw [this]
  exact mul_mem (pow_mem hA _) (mul_mem (pow_mem hs _) hm)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
