-- Prove2me | solution 1 for GlobalTheory.KSLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:10:11.171501+00:00
-- url     : https://prove2.me/submissions/875175fd-a58b-4ab4-8c86-7c2c40b4e3ab

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits NumberField

theorem solution {R A : Type} [CommRing R] [CommRing A] (ρ : R →+* A) (hρ : ρ.FormallySmooth)
    (D : Derivation ℤ R R) : ∃ σ : A →+* DualNumber A, (∀ a, (σ a).fst = a) ∧ ∀ r, (σ (ρ r)).snd = ρ (D r) := by
  let φ : R →+* DualNumber A :=
    { toFun := fun r => TrivSqZeroExt.inl (ρ r) + TrivSqZeroExt.inr (ρ (D r))
      map_one' := by simp
      map_mul' := by
        intro r s
        ext
        · simp
        · simp [Derivation.leibniz, mul_comm, add_comm]
      map_zero' := by simp
      map_add' := by
        intro r s
        ext
        · simp
        · simp }
  let _ : Algebra R A := ρ.toAlgebra
  let _ : Algebra R (DualNumber A) := φ.toAlgebra
  have _ : Algebra.FormallySmooth R A := hρ
  let g : DualNumber A →ₐ[R] A :=
    { TrivSqZeroExt.fstHom A A A with
      commutes' := by intro r; simp [Algebra.algebraMap_eq_smul_one, φ, RingHom.algebraMap_toAlgebra] }
  have hg : Function.Surjective g := fun a => ⟨TrivSqZeroExt.inl a, by simp [g]⟩
  have hnil : IsNilpotent (RingHom.ker (g : DualNumber A →+* A)) := by
    refine ⟨2, ?_⟩
    have hsq : RingHom.ker (g : DualNumber A →+* A) ^ 2 =
        RingHom.ker (g : DualNumber A →+* A) * RingHom.ker (g : DualNumber A →+* A) := sq _
    rw [hsq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := by simpa [g] using hx
    have hy' : y.fst = 0 := by simpa [g] using hy
    have : x * y = 0 := by
      ext <;> simp [hx', hy']
    simpa using this
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R A) g hg hnil
  refine ⟨(σ : A →+* DualNumber A), fun a => ?_, fun r => ?_⟩
  · have := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R A) g hg hnil a
    exact this
  · have := σ.commutes r
    have h2 : algebraMap R (DualNumber A) r = φ r := rfl
    have h3 : algebraMap R A r = ρ r := rfl
    rw [h3, h2] at this
    show (σ (ρ r)).snd = _
    rw [this]
    simp [φ]

