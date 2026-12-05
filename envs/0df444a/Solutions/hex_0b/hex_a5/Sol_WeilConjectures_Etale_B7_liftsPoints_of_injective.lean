-- Prove2me | solution 1 for WeilConjectures.Etale.B7.liftsPoints_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:13.663238+00:00
-- url     : https://prove2.me/submissions/a7a06ce4-0652-4526-84e3-bc08dfa48e8a

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.liftsPoints_of_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Integral injective ring maps lift geometric points -/
theorem _root_.solution {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [Algebra.IsIntegral B C] (hinj : Function.Injective (algebraMap B C)) : LiftsPoints B C := by
  intro Ω _ _ φ
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P, -, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := C)
    (RingHom.ker φ) ⊥ (by
      intro x hx
      have : algebraMap B C x = 0 := hx
      rw [hinj (this.trans (map_zero _).symm)]
      exact (RingHom.ker φ).zero_mem)
  let p := P.comap (algebraMap B C)
  have hle : p ≤ RingHom.ker φ := hPc.le
  let φ' : B ⧸ p →+* Ω := Ideal.Quotient.lift p φ fun x hx ↦ hle hx
  have hφ' : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ P.comap _
    rw [hPc]
    exact hx
  let _ : Algebra (B ⧸ p) Ω := φ'.toAlgebra
  have : FaithfulSMul (B ⧸ p) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ'
  have : FaithfulSMul (B ⧸ p) (C ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.quotientMap_injective
  have : Algebra.IsIntegral (B ⧸ p) (C ⧸ P) := Algebra.IsIntegral.quotient
  let L := IsAlgClosed.lift (M := Ω) (R := B ⧸ p) (S := C ⧸ P)
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk P), ?_⟩
  ext b
  change L (Ideal.Quotient.mk P (algebraMap B C b)) = φ b
  have : Ideal.Quotient.mk P (algebraMap B C b) =
      algebraMap (B ⧸ p) (C ⧸ P) (Ideal.Quotient.mk p b) := rfl
  rw [this, L.commutes]
  rfl

end WeilConjectures.Etale.B7
end

end
