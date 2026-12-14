-- Prove2me | solution 1 for FourCubes.Minimum.no_fixed_prime_on_affine_progression
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:46:32.45879+00:00
-- url     : https://prove2.me/submissions/4de3b5c1-1339-4d1a-8015-7ca8d6199ed9

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false


section

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum





/-- The affine progression assembled to exclude poles has no fixed
common prime divisor. At primes of its modulus use the prescribed value.
At other primes the progression reaches the residue of the base point. -/
theorem _root_.solution {σ ι : Type*}
    (H : ι → MvPolynomial σ ℤ) (s₀ r : σ → ℤ) (M : ℤ)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hresidue : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ M → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r) :
    ∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + M*t i) := by
  intro p hp
  by_cases hm : (p : ℤ) ∣ M
  · obtain ⟨j,hj⟩ := hresidue p hp hm
    exact ⟨fun _ => 0, j, by simpa using hj⟩
  · letI : Fact p.Prime := ⟨hp⟩
    let z (i : σ) : ZMod p := ((s₀ i : ZMod p)-(r i : ZMod p))/(M : ZMod p)
    let t (i : σ) : ℤ := (z i).val
    have hm0 : (M : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
    have ht (i : σ) : (t i : ZMod p) = z i := by
      dsimp only [t]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hpoint (i : σ) : ((r i + M*t i : ℤ) : ZMod p) = (s₀ i : ZMod p) := by
      rw [Int.cast_add, Int.cast_mul, ht, mul_comm (M : ZMod p)]
      simp only [z, div_mul_cancel₀ _ hm0]
      ring
    obtain ⟨j,hj⟩ := hbase p hp
    refine ⟨t, j, ?_⟩
    intro hd
    have hcast (v : σ → ℤ) :
        ((H j).eval v : ZMod p) = (H j).eval₂ (Int.castRingHom (ZMod p)) (fun i => (v i : ZMod p)) := by
      exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod p)) v (H j)
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [hcast, show (fun i => ((r i + M*t i : ℤ) : ZMod p)) = _ from funext hpoint, ← hcast] at he
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)









end FourCubes.Minimum

end
