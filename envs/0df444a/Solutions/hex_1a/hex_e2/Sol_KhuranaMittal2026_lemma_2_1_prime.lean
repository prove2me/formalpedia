-- Prove2me | solution 1 for KhuranaMittal2026.lemma_2_1_prime
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:30:56.023219+00:00
-- url     : https://prove2.me/submissions/65876b43-f3f2-41b9-b5b3-a5e96f6216e2

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaSolB

lemma unit_of_primes {M N : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M]
    [Monoid N] (f : M →* N) (a : M) (ha : a ≠ 0)
    (h : ∀ q, Prime q → q ∣ a → IsUnit (f q)) : IsUnit (f a) := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ u hu => exact hu.map f
  | h₃ a q ha' hq ih =>
    rw [map_mul]
    refine IsUnit.mul (h q hq (dvd_mul_right q a)) ?_
    have ha0 : a ≠ 0 := by
      rintro rfl; exact ha (mul_zero q)
    exact ih ha0 (fun r hr hra => h r hr (dvd_mul_of_dvd_right hra q))

end KhuranaSolB

open KhuranaSolB in
theorem solution {A : Type*} [CommRing A] [IsDomain A] (R : ℕ → Subring A)
    (hmono : Monotone R) (hufd : ∀ i, UniqueFactorizationMonoid ↥(R i)) (p : ↥(⨆ i, R i))
    (hp : Irreducible p) : Prime p := by
  have hdir : Directed (· ≤ ·) R := hmono.directed_le
  have mem : ∀ s : ↥(⨆ i, R i), ∃ i, (s : A) ∈ R i := fun s =>
    (Subring.mem_iSup_of_directed hdir).1 s.2
  refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨i1, h1⟩ := mem p
  obtain ⟨i2, h2⟩ := mem x
  obtain ⟨i3, h3⟩ := mem y
  obtain ⟨i4, h4⟩ := mem z
  set j := max (max i1 i2) (max i3 i4)
  have hP : (p : A) ∈ R j := hmono (by omega) h1
  have hX : (x : A) ∈ R j := hmono (by omega) h2
  have hY : (y : A) ∈ R j := hmono (by omega) h3
  have hZ : (z : A) ∈ R j := hmono (by omega) h4
  haveI := hufd j
  let ι : ↥(R j) →+* ↥(⨆ i, R i) := Subring.inclusion (le_iSup R j)
  have hι : ∀ a : ↥(R j), ((ι a : ↥(⨆ i, R i)) : A) = (a : A) := fun a => rfl
  have hιinj : Function.Injective ι := by
    intro a b h
    apply Subtype.ext
    have := congrArg (fun s : ↥(⨆ i, R i) => (s : A)) h
    simpa [hι] using this
  set P : ↥(R j) := ⟨p, hP⟩
  set X : ↥(R j) := ⟨x, hX⟩
  set Y : ↥(R j) := ⟨y, hY⟩
  set Z : ↥(R j) := ⟨z, hZ⟩
  have eP : ι P = p := Subtype.ext rfl
  have eX : ι X = x := Subtype.ext rfl
  have eY : ι Y = y := Subtype.ext rfl
  have eZ : ι Z = z := Subtype.ext rfl
  have hPZ : X * Y = P * Z := by
    apply hιinj
    rw [map_mul, map_mul, eP, eX, eY, eZ, hz]
  have hP0 : P ≠ 0 := by
    intro h
    apply hp.ne_zero
    rw [← eP, h, map_zero]
  -- a prime factor of P that is not a unit in the union
  have hq : ∃ q : ↥(R j), Prime q ∧ q ∣ P ∧ ¬ IsUnit (ι q) := by
    by_contra hcon
    push Not at hcon
    apply hp.not_isUnit
    rw [← eP]
    exact unit_of_primes (ι : ↥(R j) →* ↥(⨆ i, R i)) P hP0
      (fun q hq hqP => hcon q hq hqP)
  obtain ⟨q, hqprime, ⟨w, hw⟩, hqu⟩ := hq
  have hpw : p = ι q * ι w := by rw [← eP, hw, map_mul]
  have hwu : IsUnit (ι w) := by
    rcases hp.isUnit_or_isUnit hpw with h | h
    · exact absurd h hqu
    · exact h
  have hpq : p ∣ ι q := by
    obtain ⟨u, hu⟩ := hwu
    refine ⟨↑u⁻¹, ?_⟩
    rw [hpw, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hqXY : q ∣ X * Y := by
    rw [hPZ]; exact dvd_mul_of_dvd_left ⟨w, hw⟩ Z
  rcases hqprime.dvd_or_dvd hqXY with ⟨e, he⟩ | ⟨e, he⟩
  · left
    refine dvd_trans hpq ⟨ι e, ?_⟩
    rw [← eX, he, map_mul]
  · right
    refine dvd_trans hpq ⟨ι e, ?_⟩
    rw [← eY, he, map_mul]
