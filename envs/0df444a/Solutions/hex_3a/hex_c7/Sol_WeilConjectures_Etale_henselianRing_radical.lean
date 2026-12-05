-- Prove2me | solution 1 for WeilConjectures.Etale.henselianRing_radical
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:50.189586+00:00
-- url     : https://prove2.me/submissions/03e336a5-8dab-42a1-a87b-095f6c5a53c7

import Mathlib
import Theorems.hex_69.hex_85.Thm_WeilConjectures_Etale_isUnit_mk_of_isUnit_mk_radical

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselianRing_radical`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- A pair henselian along I is henselian along its radical -/
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R)
    [hI : HenselianRing R I] : HenselianRing R I.radical := by
  refine ⟨?_, ?_⟩
  · calc I.radical ≤ I.jacobson := Ideal.radical_le_jacobson
      _ ≤ (⊥ : Ideal R).jacobson.jacobson := Ideal.jacobson_mono hI.jac
      _ = (⊥ : Ideal R).jacobson := Ideal.jacobson_idem
  · intro f hf a₀ h₁ h₂
    have hev : ∀ (p : Polynomial R) (b : R),
        Polynomial.aeval (Ideal.Quotient.mk I b) p = Ideal.Quotient.mk I (p.eval b) :=
      fun p b ↦ by
        rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    have hnil : IsNilpotent (Polynomial.aeval (Ideal.Quotient.mk I a₀) f) := by
      obtain ⟨n, hn⟩ := h₁
      exact ⟨n, by rw [hev, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    have hunit : IsUnit (Polynomial.aeval (Ideal.Quotient.mk I a₀) (Polynomial.derivative f)) := by
      rw [hev]; exact isUnit_mk_of_isUnit_mk_radical I _ h₂
    obtain ⟨r, ⟨hr₁, hr₂⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hnil hunit
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hnb : IsNilpotent (Ideal.Quotient.mk I b - Ideal.Quotient.mk I a₀) := by
      rw [← neg_sub]; exact hr₁.neg
    have hb₁ : f.eval b ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hev]; exact hr₂
    have hb₂ : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative f).eval b)) := by
      rw [← hev]
      exact Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub hunit hnb
    obtain ⟨a, ha₁, ha₂⟩ := hI.is_henselian f hf b hb₁ hb₂
    refine ⟨a, ha₁, ?_⟩
    have hba : b - a₀ ∈ I.radical := by
      obtain ⟨n, hn⟩ := hnb
      refine ⟨n, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub]; exact hn
    have e : a - a₀ = (a - b) + (b - a₀) := by ring
    rw [e]
    exact add_mem (Ideal.le_radical ha₂) hba

end WeilConjectures.Etale
end

end
