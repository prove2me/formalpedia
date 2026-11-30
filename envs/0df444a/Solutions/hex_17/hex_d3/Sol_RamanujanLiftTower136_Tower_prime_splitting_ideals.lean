-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.prime_splitting_ideals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:46.042131+00:00
-- url     : https://prove2.me/submissions/400b8029-8b8e-4e03-bc47-3570bfd09998

import Definitions.hex_b8.hex_bb.Def_RLT136_LibE

namespace RamanujanLiftTower136.Tower.PP136
open RamanujanLiftTower136.Tower
open Pointwise

lemma omegaO_sq : omegaO * omegaO = omegaO + 4 := by
  apply NumberField.RingOfIntegers.coe_injective
  show (omegaO : F) * (omegaO : F) = (omegaO : F) + ((4 : OF) : F)
  rw [coe_omegaO, show ((4 : OF) : F) = 4 by push_cast; rfl]
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num

def Pp (p : ℕ) : Ideal OF := Ideal.span {x : OF | algebraMap OF F x = (p : F) ∨
  algebraMap OF F x = omega - (1 - (smallerRoot p : F))}

lemma P_eq (p : ℕ) : P p = Ideal.span {(p : OF), omegaO - (smallerRoot p : OF)} := by
  unfold P; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; apply NumberField.RingOfIntegers.coe_injective; rw [h, map_natCast]
    · right; apply NumberField.RingOfIntegers.coe_injective
      rw [h, map_sub, map_natCast]; rfl
  · rintro (rfl | rfl)
    · left; rw [map_natCast]
    · right; rw [map_sub, map_natCast]; rfl

lemma Pp_eq (p : ℕ) : Pp p = Ideal.span {(p : OF), omegaO - (1 - (smallerRoot p : OF))} := by
  unfold Pp; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; apply NumberField.RingOfIntegers.coe_injective; rw [h, map_natCast]
    · right; apply NumberField.RingOfIntegers.coe_injective
      rw [h, map_sub, map_sub, map_one, map_natCast]; rfl
  · rintro (rfl | rfl)
    · left; rw [map_natCast]
    · right; rw [map_sub, map_sub, map_one, map_natCast]; rfl

lemma not_dvd (p : ℕ) (hp : admissible p) : ¬ (p : ℤ) ∣ 2 * (smallerRoot p : ℤ) - 1 := by
  rintro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (smallerRoot_spec p hp).2
  have h17 : (p : ℤ) ∣ 17 := ⟨p * m ^ 2 - 4 * k, by nlinarith⟩
  have : p ∣ 17 := by exact_mod_cast h17
  rcases (Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp this with rfl
  have := hp.2; norm_num at this

theorem split (p : ℕ) (hp : admissible p) : P p * Pp p = Ideal.span {(p : OF)} := by
  set s : ℤ := (smallerRoot p : ℤ)
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (smallerRoot_spec p hp).2
  have hcop : IsCoprime (p : ℤ) (2 * s - 1) :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.1).irreducible).2 (not_dvd p hp)
  obtain ⟨u, v, huv⟩ := hcop
  rw [P_eq, Pp_eq, Ideal.span_mul_span']
  have hsO : ((smallerRoot p : ℕ) : OF) = (s : OF) := by simp [s]
  rw [hsO]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨p, by ring⟩
    · exact ⟨omegaO - (1 - s), by ring⟩
    · exact ⟨omegaO - s, by ring⟩
    · refine ⟨-(k : OF), ?_⟩
      have hk' : s ^ 2 - s - 4 = (p : ℤ) * k := hk
      have hkO := congrArg (Int.cast (R := OF)) hk'
      push_cast at hkO
      linear_combination hkO - omegaO_sq
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have m1 : (p : OF) * p ∈ Ideal.span ((({(p : OF), omegaO - (s : OF)} : Set OF) *
        {(p : OF), omegaO - (1 - (s : OF))})) := Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have m2 : (p : OF) * (omegaO - (1 - s)) ∈ Ideal.span ((({(p : OF), omegaO - (s : OF)} : Set OF) *
        {(p : OF), omegaO - (1 - (s : OF))})) := Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have m3 : (omegaO - s) * (p : OF) ∈ Ideal.span ((({(p : OF), omegaO - (s : OF)} : Set OF) *
        {(p : OF), omegaO - (1 - (s : OF))})) := Ideal.subset_span (Set.mul_mem_mul (by simp) (by simp))
    have key : (p : OF) = (u : OF) * ((p : OF) * p) + (v : OF) * ((p : OF) * (omegaO - (1 - s)) -
        (omegaO - s) * (p : OF)) := by
      have huvO : (u : OF) * p + (v : OF) * (2 * s - 1) = 1 := by exact_mod_cast huv
      linear_combination (-(p : OF)) * huvO
    have hm := Ideal.add_mem _ (Ideal.mul_mem_left _ (u : OF) m1)
      (Ideal.mul_mem_left _ (v : OF) (Ideal.sub_mem _ m2 m3))
    rwa [← key] at hm

theorem P_ne_Pp (p : ℕ) (hp : admissible p) : P p ≠ Pp p := by
  intro h
  set s : ℤ := (smallerRoot p : ℤ)
  have hroot : ((1 - s : ℤ) : ZMod p) ^ 2 - ((1 - s : ℤ) : ZMod p) - 4 = 0 := by
    have := root_zmod p hp
    push_cast [s] at this ⊢
    linear_combination this
  let φ := toZMod p ((1 - s : ℤ) : ZMod p) hroot
  have hω : φ omegaO = ((1 - s : ℤ) : ZMod p) := by
    show toZMod p _ hroot omegaO = _
    rw [toZMod_apply]
    have hc := coords_eq omegaO 0 1 (by rw [coe_omegaO]; ext <;> simp)
    rw [hc.1, hc.2]; simp
  have hker : Pp p ≤ RingHom.ker φ := by
    rw [Pp_eq, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sub, map_one, map_natCast, hω]
      push_cast [s]; ring
  have hmem := hker (h ▸ omega_sub_mem_P p)
  rw [RingHom.mem_ker, map_sub, map_natCast, hω] at hmem
  apply not_dvd p hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [s] at hmem ⊢
  linear_combination -hmem

end RamanujanLiftTower136.Tower.PP136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ p : ℕ, admissible p →
      P p * Ideal.span {x : OF | algebraMap OF F x = (p : F) ∨ algebraMap OF F x = omega - (1 - (smallerRoot p : F))} = Ideal.span {(p : OF)} ∧
      P p ≠ Ideal.span {x : OF | algebraMap OF F x = (p : F) ∨ algebraMap OF F x = omega - (1 - (smallerRoot p : F))} := fun p hp =>
  ⟨RamanujanLiftTower136.Tower.PP136.split p hp, RamanujanLiftTower136.Tower.PP136.P_ne_Pp p hp⟩
