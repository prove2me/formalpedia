-- Prove2me | solution 1 for StationaryPhase.cubic_square_sum
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:37:01.345012+00:00
-- url     : https://prove2.me/submissions/99ca9f75-e2e7-41e7-891c-6da789d56457

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace StationaryPhase

variable {n : ℕ} [NeZero n]

private def reduce (n : ℕ) : ZMod (n * n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_right n n) _

private def lift (x : ZMod n) : ZMod (n * n) := x.val

private def step (x : ZMod n) : ZMod (n * n) := (n : ZMod (n * n)) * lift x

private theorem reduce_lift (x : ZMod n) : reduce n (lift x) = x := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

omit [NeZero n] in
private theorem reduce_step (x : ZMod n) : reduce n (step x) = 0 := by
  rw [step, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

omit [NeZero n] in
private theorem modulus_mul_self : (n : ZMod (n * n)) * n = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_self]

private theorem stdAddChar_natCast {m : ℕ} [NeZero m] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod m) = Complex.exp (2 * Real.pi * Complex.I * k / m) := by
  exact_mod_cast ZMod.stdAddChar_coe (N := m) (k : ℤ)

private theorem stdAddChar_mul_reduce (x : ZMod (n * n)) :
    ZMod.stdAddChar ((n : ZMod (n * n)) * x) = ZMod.stdAddChar (reduce n x) := by
  calc
    _ = ZMod.stdAddChar ((n * x.val : ℕ) : ZMod (n * n)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = ZMod.stdAddChar (x.val : ZMod n) := by
      rw [stdAddChar_natCast, stdAddChar_natCast]
      push_cast
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
      congr 1
      field_simp
    _ = _ := by rw [← map_natCast (reduce n), ZMod.natCast_zmod_val]

private theorem stdAddChar_step (x : ZMod n) :
    ZMod.stdAddChar (step x) = ZMod.stdAddChar x := by
  rw [step, stdAddChar_mul_reduce, reduce_lift]

private theorem step_add (x y : ZMod n) : step (x + y) = step x + step y := by
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_add_eq_mul, stdAddChar_step, stdAddChar_step, stdAddChar_step,
    AddChar.map_add_eq_mul]

private theorem step_injective : Function.Injective (step (n := n)) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  simpa only [stdAddChar_step] using congrArg ZMod.stdAddChar h

omit [NeZero n] in
private theorem step_zero : step (0 : ZMod n) = 0 := by simp [step, lift]

private theorem mul_modulus_eq_step (x : ZMod (n * n)) :
    (n : ZMod (n * n)) * x = step (reduce n x) := by
  apply ZMod.injective_stdAddChar
  rw [stdAddChar_mul_reduce, stdAddChar_step]

omit [NeZero n] in
private theorem step_sq (x : ZMod n) : step x ^ 2 = 0 := by
  rw [step, mul_pow, pow_two (n : ZMod (n * n)), modulus_mul_self, zero_mul]

private theorem finEquiv_as_val {m : ℕ} [NeZero m] (x : Fin m) :
    ((ZMod.finEquiv m x).val : ℕ) = x.val := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ k => rfl

private def digits (n : ℕ) [NeZero n] : ZMod n × ZMod n ≃ ZMod (n * n) :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm).trans <|
      finProdFinEquiv.trans (ZMod.finEquiv (n * n)).toEquiv

private theorem digits_apply (x : ZMod n × ZMod n) :
    digits n x = lift x.1 + step x.2 := by
  dsimp [digits, lift, step]
  have h₁ := finEquiv_as_val ((ZMod.finEquiv n).toEquiv.symm x.1)
  have h₂ := finEquiv_as_val ((ZMod.finEquiv n).toEquiv.symm x.2)
  change ((ZMod.finEquiv n).toEquiv ((ZMod.finEquiv n).toEquiv.symm x.1)).val = _ at h₁
  change ((ZMod.finEquiv n).toEquiv ((ZMod.finEquiv n).toEquiv.symm x.2)).val = _ at h₂
  rw [Equiv.apply_symm_apply] at h₁ h₂
  calc
    _ = ((((ZMod.finEquiv n).toEquiv.symm x.1).val +
        n * ((ZMod.finEquiv n).toEquiv.symm x.2).val : ℕ) : ZMod (n * n)) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (n*n) _), finEquiv_as_val]
      rfl
    _ = _ := by rw [← h₁, ← h₂, Nat.cast_add, Nat.cast_mul]

private theorem reduce_digits (x : ZMod n × ZMod n) :
    reduce n (digits n x) = x.1 := by
  rw [digits_apply, map_add, reduce_lift, reduce_step, add_zero]

private theorem exists_step (x : ZMod (n * n)) (hx : reduce n x = 0) :
    ∃ d : ZMod n, step d = x := by
  obtain ⟨⟨u,v⟩, rfl⟩ := (digits n).surjective x
  rw [reduce_digits] at hx
  change u = 0 at hx
  subst u
  exact ⟨v, by rw [digits_apply]; simp [lift]⟩

private theorem cubic_add_square_zero {R : Type*} [CommRing R] (x d : R) (hd : d ^ 2 = 0) :
    (x + d) ^ 3 - 3 * (x + d) = (x ^ 3 - 3 * x) + d * (3 * (x ^ 2 - 1)) := by
  linear_combination (3 * x + d) * hd

private theorem square_add_square_zero {R : Type*} [CommRing R] (x d : R) (hd : d ^ 2 = 0) :
    (x + d) ^ 2 = x ^ 2 + d * (2 * x) := by
  linear_combination hd

private theorem cubic_digit_character (a : ZMod (n * n)) (y z : ZMod n) :
    let x := digits n (y, z)
    ZMod.stdAddChar (a * (x ^ 3 - 3 * x)) =
      ZMod.stdAddChar (a * ((lift y) ^ 3 - 3 * lift y)) *
        ZMod.stdAddChar (z * ((3 * reduce n a) * (y ^ 2 - 1))) := by
  dsimp only
  rw [digits_apply, cubic_add_square_zero _ _ (step_sq z), mul_add, AddChar.map_add_eq_mul]
  congr 1
  rw [step, show a * (↑n * lift z * (3 * (lift y ^ 2 - 1))) =
      (n : ZMod (n * n)) * (lift z * (3 * a * (lift y ^ 2 - 1))) by ring,
    stdAddChar_mul_reduce]
  simp only [map_mul, map_ofNat, map_sub, map_pow, map_one, reduce_lift]

private theorem stationary_residue_sum (a : ZMod (n * n))
    (ha : IsUnit (3 * reduce n a)) :
    (∑ x : ZMod (n * n), ZMod.stdAddChar (a * (x ^ 3 - 3 * x))) =
      (n : ℂ) * ∑ y ∈ Finset.univ.filter (fun v : ZMod n => v ^ 2 = 1),
        ZMod.stdAddChar (a * ((lift y) ^ 3 - 3 * lift y)) := by
  classical
  rw [← (digits n).sum_comp (fun x => ZMod.stdAddChar (a * (x ^ 3 - 3 * x))),
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [cubic_digit_character, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases hy : y ^ 2 = 1
  · simp [hy, mul_comm]
  · have hne : (3 * reduce n a) * (y ^ 2 - 1) ≠ 0 := by
      intro h
      apply hy
      apply sub_eq_zero.mp
      apply ha.mul_right_inj.mp
      simpa only [mul_zero] using h
    simp [hy, hne]

omit [NeZero n] in
private theorem reduce_root {x : ZMod (n * n)} (hx : x ^ 2 = 1) :
    (reduce n x) ^ 2 = 1 := by
  simpa only [map_pow, map_one] using congrArg (reduce n) hx

private theorem root_digit_unique (h₂ : IsUnit (2 : ZMod n)) (y : ZMod n) (hy : y ^ 2 = 1) :
    ∃! z : ZMod n, (digits n (y, z)) ^ 2 = 1 := by
  have hd0 : reduce n (lift y ^ 2 - 1) = 0 := by
    rw [map_sub, map_pow, reduce_lift, map_one, hy, sub_self]
  obtain ⟨d, hd⟩ := exists_step _ hd0
  let b : ZMod n := 2 * y
  have hbu : IsUnit b := h₂.mul (IsUnit.of_mul_eq_one y (by simpa only [pow_two] using hy))
  have htranslate (z : ZMod n) : (digits n (y, z)) ^ 2 - 1 = step (d + b * z) := by
    rw [digits_apply, square_add_square_zero _ _ (step_sq z), step_add, hd]
    have he : step z * (2 * lift y) = step (b * z) := by
      rw [step, mul_assoc, mul_modulus_eq_step]
      simp only [map_mul, map_ofNat, reduce_lift, b]
      congr 1
      ring
    rw [← he]
    ring
  have hzero (z : ZMod n) : (digits n (y, z)) ^ 2 = 1 ↔ d + b * z = 0 := by
    rw [← sub_eq_zero, htranslate z, ← step_zero]
    exact step_injective.eq_iff
  obtain ⟨u, hu⟩ := hbu
  let z : ZMod n := (↑u⁻¹ : ZMod n) * (-d)
  have hz : b * z = -d := by
    dsimp [z]
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨z, (hzero z).2 (by rw [hz]; ring), ?_⟩
  intro w hw
  apply (show IsUnit b from ⟨u, hu⟩).mul_right_inj.mp
  rw [hz]
  have hw' := (hzero w).1 hw
  linear_combination hw'

private theorem phase_at_root (y z : ZMod n) (hx : (digits n (y, z)) ^ 2 = 1) :
    (lift y) ^ 3 - 3 * lift y = -2 * digits n (y, z) := by
  have hy : y ^ 2 = 1 := by
    simpa only [reduce_digits] using reduce_root hx
  have hterm : step z * (3 * ((lift y) ^ 2 - 1)) = 0 := by
    rw [step, mul_assoc, mul_modulus_eq_step]
    simp only [map_mul, reduce_lift, map_ofNat, map_sub, map_pow, map_one, hy,
      sub_self, mul_zero, step_zero]
  have he : (digits n (y, z)) ^ 3 - 3 * digits n (y, z) = (lift y) ^ 3 - 3 * lift y := by
    rw [digits_apply, cubic_add_square_zero _ _ (step_sq z), hterm, add_zero]
  rw [← he]
  calc
    _ = digits n (y, z) * ((digits n (y, z)) ^ 2 - 3) := by ring
    _ = _ := by rw [hx]; ring

private theorem root_sum_eq_residue_sum (a : ZMod (n * n)) (h₂ : IsUnit (2 : ZMod n)) :
    (∑ v ∈ Finset.univ.filter (fun w : ZMod (n * n) => w ^ 2 = 1),
        ZMod.stdAddChar (a * (-2 * v))) =
      ∑ y ∈ Finset.univ.filter (fun v : ZMod n => v ^ 2 = 1),
        ZMod.stdAddChar (a * ((lift y) ^ 3 - 3 * lift y)) := by
  classical
  simp only [Finset.sum_filter]
  rw [← (digits n).sum_comp (fun v => if v ^ 2 = 1 then ZMod.stdAddChar (a * (-2 * v)) else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ^ 2 = 1
  · obtain ⟨z, hz, huniq⟩ := root_digit_unique h₂ y hy
    simp only [if_pos hy]
    calc
      _ = ∑ w : ZMod n, if w = z then
          ZMod.stdAddChar (a * ((lift y) ^ 3 - 3 * lift y)) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : (digits n (y, w)) ^ 2 = 1
        · rw [if_pos hw, if_pos (huniq w hw), phase_at_root y w hw]
        · have hne : w ≠ z := fun h => hw (h.symm ▸ hz)
          rw [if_neg hw, if_neg hne]
      _ = _ := by simp
  · simp only [if_neg hy]
    refine Finset.sum_eq_zero fun w _ => ?_
    apply if_neg
    intro hw
    apply hy
    simpa only [reduce_digits] using reduce_root hw

/-- A cubic sum modulo a square localizes to the square roots of one. -/
theorem cubic_square_sum (a : ZMod (n * n)) (hn : n.Coprime 6) (ha : IsUnit a) :
    (∑ x : ZMod (n * n), ZMod.stdAddChar (a * (x ^ 3 - 3 * x))) =
      (n : ℂ) * ∑ v ∈ Finset.univ.filter (fun w : ZMod (n * n) => w ^ 2 = 1),
        ZMod.stdAddChar (a * (-2 * v)) := by
  have hc₂ : (2 : ℕ).Coprime n := hn.symm.coprime_dvd_left (by decide : 2 ∣ 6)
  have hc₃ : (3 : ℕ).Coprime n := hn.symm.coprime_dvd_left (by decide : 3 ∣ 6)
  have h₂ : IsUnit (2 : ZMod n) := ⟨ZMod.unitOfCoprime 2 hc₂, by simp⟩
  have h₃ : IsUnit (3 : ZMod n) := ⟨ZMod.unitOfCoprime 3 hc₃, by simp⟩
  rw [stationary_residue_sum a (h₃.mul (ha.map (reduce n))), root_sum_eq_residue_sum a h₂]

end StationaryPhase

theorem solution {n : ℕ} [NeZero n] (a : ZMod (n * n)) (hn : n.Coprime 6) (ha : IsUnit a) :
    (∑ x : ZMod (n * n), ZMod.stdAddChar (a * (x ^ 3 - 3 * x))) =
      (n : ℂ) * ∑ v ∈ Finset.univ.filter (fun w : ZMod (n * n) => w ^ 2 = 1),
        ZMod.stdAddChar (a * (-2 * v)) := by
  exact StationaryPhase.cubic_square_sum a hn ha
