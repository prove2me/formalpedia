-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.char_mod_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:39:39.880315+00:00
-- url     : https://prove2.me/submissions/a859d9a6-a293-4a9e-aad9-1777abd0add6

import Mathlib

set_option autoImplicit false

noncomputable section

namespace CKKSAux_chr

open Complex

lemma five_pow (e : ℕ) : ∃ a : ℕ, 5 ^ (2 ^ e) = 1 + 2 ^ (e + 2) * (2 * a + 1) := by
  induction e with
  | zero => exact ⟨0, by norm_num⟩
  | succ e ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2 ^ e * (2 * a + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, ha]
    ring

lemma two_pow_zero (q : ℕ) : (2 : ZMod (2 ^ (q + 3))) ^ (q + 3) = 0 := by
  have := ZMod.natCast_self (2 ^ (q + 3))
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

lemma two_pow_ne_zero (q : ℕ) : (2 : ZMod (2 ^ (q + 3))) ^ (q + 2) ≠ 0 := by
  intro h
  have h' : ((2 ^ (q + 2) : ℕ) : ZMod (2 ^ (q + 3))) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by positivity) h'
  have : 2 ^ (q + 2) < 2 ^ (q + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

lemma five_pow_half (q : ℕ) :
    (5 : ZMod (2 ^ (q + 3))) ^ (2 ^ q) = 1 + 2 ^ (q + 2) := by
  obtain ⟨a, ha⟩ := five_pow q
  have h1 : ((5 ^ (2 ^ q) : ℕ) : ZMod (2 ^ (q + 3))) = (5 : ZMod (2 ^ (q + 3))) ^ (2 ^ q) := by
    push_cast; rfl
  rw [← h1, ha]
  push_cast
  have h0 := two_pow_zero q
  have : (2 : ZMod (2 ^ (q + 3))) ^ (q + 2) * (2 * (a : ZMod _) + 1)
      = 2 ^ (q + 2) + 2 ^ (q + 3) * (a : ZMod (2 ^ (q + 3))) := by ring
  rw [this, h0]; ring

lemma five_pow_full (q : ℕ) : (5 : ZMod (2 ^ (q + 3))) ^ (2 ^ (q + 1)) = 1 := by
  rw [show 2 ^ (q + 1) = 2 ^ q * 2 by ring, pow_mul, five_pow_half]
  have h0 := two_pow_zero q
  have : ((1 : ZMod (2 ^ (q + 3))) + 2 ^ (q + 2)) ^ 2 = 1 + 2 ^ (q + 3) * (1 + 2 ^ (q + 1)) := by
    ring
  rw [this, h0]; ring

lemma cop (q : ℕ) : Nat.Coprime 5 (2 ^ (q + 3)) :=
  Nat.Coprime.pow_right _ (by norm_num)

/-- the unit 5 -/
def g (q : ℕ) : (ZMod (2 ^ (q + 3)))ˣ := ZMod.unitOfCoprime 5 (cop q)

lemma g_val (q : ℕ) : ((g q : (ZMod (2 ^ (q + 3)))ˣ) : ZMod (2 ^ (q + 3))) = 5 := by
  simp [g]

lemma g_pow_val (q i : ℕ) : (((g q) ^ i : (ZMod (2 ^ (q + 3)))ˣ) : ZMod (2 ^ (q + 3))) = 5 ^ i := by
  rw [Units.val_pow_eq_pow_val, g_val]

lemma orderOf_g (q : ℕ) : orderOf (g q) = 2 ^ (q + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · intro h
    have h2 := congrArg Units.val h
    rw [g_pow_val, five_pow_half, Units.val_one] at h2
    exact two_pow_ne_zero q (by simpa using h2)
  · ext; rw [g_pow_val, five_pow_full, Units.val_one]

def sgn (q : ℕ) (b : Bool) : (ZMod (2 ^ (q + 3)))ˣ := if b then -1 else 1

lemma sgn_mul (q : ℕ) (a b : Bool) : sgn q a * sgn q b = sgn q (xor a b) := by
  cases a <;> cases b <;> simp [sgn]

lemma four_dvd (q : ℕ) : 4 ∣ 2 ^ (q + 3) := ⟨2 ^ (q + 1), by ring⟩

lemma uniq (q : ℕ) (b b' : Bool) (i i' : ℕ)
    (h : sgn q b * (g q) ^ i = sgn q b' * (g q) ^ i') : b = b' ∧ (g q) ^ i = (g q) ^ i' := by
  have hb : b = b' := by
    have h2 := congrArg (fun u : (ZMod (2 ^ (q + 3)))ˣ =>
      ZMod.castHom (four_dvd q) (ZMod 4) (u : ZMod (2 ^ (q + 3)))) h
    simp only [Units.val_mul, g_pow_val, map_mul, map_pow, map_ofNat] at h2
    have h5 : (5 : ZMod 4) = 1 := by decide
    simp only [h5, one_pow, mul_one] at h2
    cases b <;> cases b' <;>
      simp only [sgn, Bool.false_eq_true, ite_false, ite_true, Units.val_neg, Units.val_one,
        map_neg, map_one] at h2 <;> first | rfl | exact absurd h2 (by decide)
  subst hb
  exact ⟨rfl, mul_left_cancel h⟩

def f (q : ℕ) (x : Bool × Fin (2 ^ (q + 1))) : (ZMod (2 ^ (q + 3)))ˣ := sgn q x.1 * (g q) ^ x.2.val

lemma f_bij (q : ℕ) : Function.Bijective (f q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨b, i⟩ ⟨b', i'⟩ h
    obtain ⟨hb, hg⟩ := uniq q b b' i i' h
    rw [pow_eq_pow_iff_modEq, orderOf_g] at hg
    have := Nat.ModEq.eq_of_lt_of_lt hg i.2 i'.2
    simp only [Prod.mk.injEq]
    exact ⟨hb, Fin.ext this⟩
  · rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [Fintype.card_prod]
    ring

def E (q : ℕ) : (Bool × Fin (2 ^ (q + 1))) ≃ (ZMod (2 ^ (q + 3)))ˣ := Equiv.ofBijective _ (f_bij q)

def ω (q k : ℕ) : ℂ :=
  Complex.exp (((-2 * Real.pi * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)

lemma ω_pow (q k j : ℕ) : ω q k ^ j =
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [ω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ω_pow_r (q k : ℕ) : ω q k ^ (2 ^ (q + 1)) = 1 := by
  rw [ω_pow]
  have : (((-2 * Real.pi * ((2 ^ (q + 1) : ℕ) : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ)
      * Complex.I) = ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hne : ((2 ^ (q + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (-2 * Real.pi * ((2 ^ (q + 1) : ℕ) : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ)
        = -2 * Real.pi * k by field_simp]
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma ω_ne_zero (q k : ℕ) : ω q k ≠ 0 := Complex.exp_ne_zero _

def ωu (q k : ℕ) : ℂˣ := Units.mk0 (ω q k) (ω_ne_zero q k)

lemma ωu_val (q k : ℕ) : ((ωu q k : ℂˣ) : ℂ) = ω q k := rfl

lemma ωu_pow_r (q k : ℕ) : ωu q k ^ (2 ^ (q + 1)) = 1 := by
  ext; rw [Units.val_pow_eq_pow_val, ωu_val, ω_pow_r, Units.val_one]

lemma pw (q k : ℕ) (b b' : Bool) (i i' : ℕ)
    (h : sgn q b * (g q) ^ i = sgn q b' * (g q) ^ i') : ωu q k ^ i = ωu q k ^ i' := by
  have hg := (uniq q b b' i i' h).2
  rw [pow_eq_pow_iff_modEq, orderOf_g] at hg
  rw [pow_eq_pow_mod i (ωu_pow_r q k), pow_eq_pow_mod i' (ωu_pow_r q k), hg]

def chiHom (q k : ℕ) : (ZMod (2 ^ (q + 3)))ˣ →* ℂˣ where
  toFun u := ωu q k ^ ((E q).symm u).2.val
  map_one' := by
    have h1 : f q ((E q).symm 1) = 1 := Equiv.ofBijective_apply_symm_apply _ _ _
    have := pw q k ((E q).symm 1).1 false ((E q).symm 1).2.val 0 (by
      rw [show sgn q ((E q).symm 1).1 * g q ^ ((E q).symm 1).2.val = f q ((E q).symm 1) from rfl,
        h1]; simp [sgn])
    simpa using this
  map_mul' u v := by
    have hu : f q ((E q).symm u) = u := Equiv.ofBijective_apply_symm_apply _ _ _
    have hv : f q ((E q).symm v) = v := Equiv.ofBijective_apply_symm_apply _ _ _
    have huv : f q ((E q).symm (u * v)) = u * v := Equiv.ofBijective_apply_symm_apply _ _ _
    rw [← pow_add (ωu q k)]
    apply pw q k ((E q).symm (u * v)).1 (xor ((E q).symm u).1 ((E q).symm v).1)
    rw [show sgn q ((E q).symm (u * v)).1 * g q ^ ((E q).symm (u * v)).2.val
      = f q ((E q).symm (u * v)) from rfl, huv, ← sgn_mul, pow_add (g q)]
    have huv' : u * v = f q ((E q).symm u) * f q ((E q).symm v) := by rw [hu, hv]
    rw [huv']
    simp only [f]
    exact mul_mul_mul_comm _ _ _ _

lemma chiHom_spec (q k : ℕ) (b : Bool) (i : ℕ) :
    chiHom q k (sgn q b * (g q) ^ i) = ωu q k ^ i := by
  show ωu q k ^ ((E q).symm _).2.val = _
  apply pw q k _ b
  exact Equiv.ofBijective_apply_symm_apply (f q) (f_bij q) _

def chi (q k : ℕ) : DirichletCharacter ℂ (2 ^ (q + 3)) := MulChar.ofUnitHom (chiHom q k)

lemma chi_spec (q k : ℕ) (b : Bool) (i : ℕ) :
    chi q k ((sgn q b * (g q) ^ i : (ZMod (2 ^ (q + 3)))ˣ) : ZMod (2 ^ (q + 3))) = ω q k ^ i := by
  rw [chi, MulChar.ofUnitHom_coe, chiHom_spec, Units.val_pow_eq_pow_val, ωu_val]

lemma sgn_false_val (q i : ℕ) :
    ((sgn q false * (g q) ^ i : (ZMod (2 ^ (q + 3)))ˣ) : ZMod (2 ^ (q + 3))) = 5 ^ i := by
  simp [sgn, g_val]

lemma sgn_true_val (q i : ℕ) :
    ((sgn q true * (g q) ^ i : (ZMod (2 ^ (q + 3)))ˣ) : ZMod (2 ^ (q + 3))) = -(5 ^ i) := by
  simp [sgn, g_val]

lemma chi_five_pow (q k j : ℕ) : chi q k ((5 : ZMod (2 ^ (q + 3))) ^ j) = ω q k ^ j := by
  rw [← sgn_false_val, chi_spec]

lemma chi_even (q k : ℕ) : (chi q k).Even := by
  show chi q k (-1) = 1
  have := chi_spec q k true 0
  rw [sgn_true_val] at this
  simpa using this

lemma ω_half (q k : ℕ) (hk : Odd k) : ω q k ^ (2 ^ q) = -1 := by
  obtain ⟨n, rfl⟩ := hk
  rw [ω_pow]
  have : (((-2 * Real.pi * ((2 ^ q : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ)
      * Complex.I) = ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) := by
    have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (-2 * Real.pi * ((2 ^ q : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ)
        = -Real.pi * (2 * n + 1) by
        rw [show ((2 ^ (q + 1) : ℕ) : ℝ) = 2 * ((2 ^ q : ℕ) : ℝ) by push_cast; ring]
        push_cast; field_simp]
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

lemma chi_primitive (q k : ℕ) (hk : Odd k) : (chi q k).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := DirichletCharacter.conductor_dvd_level (chi q k)
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases Nat.lt_or_ge i (q + 3) with hlt | hge
  · exfalso
    have hd : 2 ^ (q + 2) ∣ 2 ^ (q + 3) := pow_dvd_pow 2 (by omega)
    have hF : (chi q k).FactorsThrough (2 ^ (q + 2)) :=
      DirichletCharacter.FactorsThrough.mono _ (DirichletCharacter.factorsThrough_conductor _)
        (by rw [hc]; exact pow_dvd_pow 2 (by omega)) hd
    have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).1 hF
    have hw : (g q) ^ (2 ^ q) ∈ (ZMod.unitsMap hd).ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [ZMod.unitsMap_def, Units.coe_map, Units.val_one, g_pow_val]
      simp only [MonoidHom.coe_coe, map_pow, map_ofNat]
      obtain ⟨a, ha⟩ := five_pow q
      have h1 : ((5 ^ (2 ^ q) : ℕ) : ZMod (2 ^ (q + 2))) = (5 : ZMod (2 ^ (q + 2))) ^ (2 ^ q) := by
        push_cast; rfl
      rw [← h1, ha]
      have h0 : ((2 ^ (q + 2) : ℕ) : ZMod (2 ^ (q + 2))) = 0 := ZMod.natCast_self _
      push_cast at h0 ⊢
      rw [h0]; ring
    have h2 := hker hw
    rw [MonoidHom.mem_ker] at h2
    have h3 := congrArg Units.val h2
    rw [MulChar.coe_toUnitHom, Units.val_one, g_pow_val, chi_five_pow, ω_half q k hk] at h3
    norm_num at h3
  · rw [hc]; congr 1; omega

end CKKSAux_chr

open CKKSAux_chr in
theorem solution (q k : ℕ) (hk : Odd k) :
    ∃ χ : DirichletCharacter ℂ (2 ^ (q + 3)), χ.IsPrimitive ∧ χ.Even ∧
      (∀ j : ℕ, χ ((5 : ZMod (2 ^ (q + 3))) ^ j) =
        Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
      ∀ g : ZMod (2 ^ (q + 3)) → ℂ, ∑ a, χ a * g a =
        ∑ j ∈ Finset.range (2 ^ (q + 1)),
          Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (g ((5 : ZMod (2 ^ (q + 3))) ^ j) + g (-((5 : ZMod (2 ^ (q + 3))) ^ j))) := by
  refine ⟨chi q k, chi_primitive q k hk, chi_even q k, fun j => by rw [chi_five_pow, ω_pow], ?_⟩
  intro G
  have hs : ∑ a, chi q k a * G a = ∑ u : (ZMod (2 ^ (q + 3)))ˣ, chi q k u * G u := by
    symm
    apply Fintype.sum_of_injective (fun u : (ZMod (2 ^ (q + 3)))ˣ => (u : ZMod (2 ^ (q + 3))))
      Units.val_injective
    · intro a ha
      have : ¬ IsUnit a := fun hu => ha ⟨hu.unit, rfl⟩
      rw [MulChar.map_nonunit _ this, zero_mul]
    · intro _; rfl
  rw [hs, ← (E q).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  show chi q k (f q (true, j) : ZMod _) * G (f q (true, j)) +
    chi q k (f q (false, j) : ZMod _) * G (f q (false, j)) = _
  simp only [f]
  rw [chi_spec, chi_spec, sgn_true_val, sgn_false_val, ω_pow]
  ring
