-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_degree_three_character_zero_monomials
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T19:46:16.162792+00:00
-- url     : https://prove2.me/submissions/cd88aacc-92e8-49b6-8699-82026cb7ca4c

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2

/-!
# The stratum of the parent: the degree-three sixth-root-character-zero monomials

The parent HodgeComputer.CycleQ2.normalChart_character_zero_degree_three asks for a
denominator S which is homogeneous of degree 3 and has sixth-root character 0.  Every
such S is a linear combination of the ten monomials

  m0 = X0^3,  m1 = X0^2 X4,  m2 = X0 X1 X3,  m3 = X0 X3 X5,  m4 = X0 X4^2,
  m5 = X1 X3 X4,  m6 = X2^3,  m7 = X2 X3^2,  m8 = X3 X4 X5,  m9 = X4^3,

and this file proves the combinatorial core of that statement: an exponent vector of
total degree 3 whose sixth-root weight is 0 mod 6 is one of these ten.

The weight of a degree-three vector is 2 d0 + d1 + 3 d3 + 2 d4 + d5, which lies in
{0,...,9}; so weight 0 mod 6 means weight 0 or weight 6, and omega resolves each
case.  The case analysis is kept in two helper lemmas whose context holds only the
degree equation and the weight equation, so that no modular hypothesis has to be
discharged by omega.
-/

/-- The degree-three monomial of sixth-root weight 0 is X2^3. -/
lemma classifyWeight0 (d : Fin 6 →₀ ℕ)
    (hde : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3)
    (hwz : 2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5 = 0) :
    d = Finsupp.single 2 3 := by
    have h0 : d 0 = 0 := by omega
    have h1 : d 1 = 0 := by omega
    have h2 : d 2 = 3 := by omega
    have h3 : d 3 = 0 := by omega
    have h4 : d 4 = 0 := by omega
    have h5 : d 5 = 0 := by omega
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

/-- The degree-three monomials of sixth-root weight 6 are the other nine. -/
lemma classifyWeight6 (d : Fin 6 →₀ ℕ)
    (hde : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3)
    (hws : 2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5 = 6) :
    (d = Finsupp.single 0 3 ∨
        d = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        d = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        d = Finsupp.single 2 3 ∨
        d = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        d = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 4 3) := by
  have h3cases : d 3 = 0 ∨ d 3 = 1 ∨ d 3 = 2 ∨ d 3 = 3 := by omega
  rcases h3cases with h3c | h3c | h3c | h3c
  · -- d 3 = 0
    have h0cases : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 ∨ d 0 = 3 := by omega
    rcases h0cases with h0c | h0c | h0c | h0c
    · -- d 0 = 0
        have h0 : d 0 = 0 := by omega
        have h1 : d 1 = 0 := by omega
        have h2 : d 2 = 0 := by omega
        have h3 : d 3 = 0 := by omega
        have h4 : d 4 = 3 := by omega
        have h5 : d 5 = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])))))))))
    · -- d 0 = 1
        have h0 : d 0 = 1 := by omega
        have h1 : d 1 = 0 := by omega
        have h2 : d 2 = 0 := by omega
        have h3 : d 3 = 0 := by omega
        have h4 : d 4 = 2 := by omega
        have h5 : d 5 = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])))))
    · -- d 0 = 2
        have h0 : d 0 = 2 := by omega
        have h1 : d 1 = 0 := by omega
        have h2 : d 2 = 0 := by omega
        have h3 : d 3 = 0 := by omega
        have h4 : d 4 = 1 := by omega
        have h5 : d 5 = 0 := by omega
        exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]))
    · -- d 0 = 3
        have h0 : d 0 = 3 := by omega
        have h1 : d 1 = 0 := by omega
        have h2 : d 2 = 0 := by omega
        have h3 : d 3 = 0 := by omega
        have h4 : d 4 = 0 := by omega
        have h5 : d 5 = 0 := by omega
        exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])
  · -- d 3 = 1
    have h0cases : d 0 = 0 ∨ d 0 = 1 := by omega
    rcases h0cases with h0c | h0c
    · -- d 0 = 0
      have h1cases : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases h1cases with h1c | h1c
      · -- d 1 = 0
            have h0 : d 0 = 0 := by omega
            have h1 : d 1 = 0 := by omega
            have h2 : d 2 = 0 := by omega
            have h3 : d 3 = 1 := by omega
            have h4 : d 4 = 1 := by omega
            have h5 : d 5 = 1 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])))))))))
      · -- d 1 = 1
            have h0 : d 0 = 0 := by omega
            have h1 : d 1 = 1 := by omega
            have h2 : d 2 = 0 := by omega
            have h3 : d 3 = 1 := by omega
            have h4 : d 4 = 1 := by omega
            have h5 : d 5 = 0 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]))))))
    · -- d 0 = 1
      have h1cases : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases h1cases with h1c | h1c
      · -- d 1 = 0
            have h0 : d 0 = 1 := by omega
            have h1 : d 1 = 0 := by omega
            have h2 : d 2 = 0 := by omega
            have h3 : d 3 = 1 := by omega
            have h4 : d 4 = 0 := by omega
            have h5 : d 5 = 1 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]))))
      · -- d 1 = 1
            have h0 : d 0 = 1 := by omega
            have h1 : d 1 = 1 := by omega
            have h2 : d 2 = 0 := by omega
            have h3 : d 3 = 1 := by omega
            have h4 : d 4 = 0 := by omega
            have h5 : d 5 = 0 := by omega
            exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])))
  · -- d 3 = 2
      have h0 : d 0 = 0 := by omega
      have h1 : d 1 = 0 := by omega
      have h2 : d 2 = 1 := by omega
      have h3 : d 3 = 2 := by omega
      have h4 : d 4 = 0 := by omega
      have h5 : d 5 = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]))))))))
  · -- d 3 = 3: the weight would be 9, not 6
    exfalso
    omega

/-- The degree-three sixth-root-character-zero exponent vectors are exactly ten. -/
theorem solution :
    ∀ (d : Fin 6 →₀ ℕ), d.degree = 3 →
      (↑(Finsupp.weight (R := ℕ) sixthRootWeight d) : ZMod 6) = 0 →
      (d = Finsupp.single 0 3 ∨
        d = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        d = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        d = Finsupp.single 2 3 ∨
        d = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        d = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 4 3) := by
  intro d hd hc
  have hsum : ∑ i, d i = 3 := by
    rw [← Finsupp.degree_eq_sum]
    exact hd
  have hle : ∀ i, d i ≤ 3 := by
    intro i
    have h := Finsupp.le_degree i d
    rw [hd] at h
    omega
  have hmod : (Finsupp.weight (R := ℕ) sixthRootWeight d) % 6 = 0 := by
    have h1 : ((Finsupp.weight (R := ℕ) sixthRootWeight d : ZMod 6).val = 0) := by
      rw [ZMod.val_eq_zero]
      exact hc
    rw [ZMod.val_natCast] at h1
    exact h1
  have hw : Finsupp.weight (R := ℕ) sixthRootWeight d = ∑ i, d i * sixthRootWeight i := by
    rw [Finsupp.weight_eq_sum (w := sixthRootWeight) d]
    congr 1
  have hde : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 := by
    have h := hsum
    simp [Fin.sum_univ_succ] at h
    omega
  have hwe : 2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5 = ∑ i, d i * sixthRootWeight i := by
    simp [Fin.sum_univ_succ, sixthRootWeight]; omega
  have hwe0 : (2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5) % 6 = 0 := by
    rw [hwe, ← hw]
    exact hmod
  have hwle : 2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5 ≤ 9 := by omega
  have hwsplit : (2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5) = 0 ∨
      (2 * d 0 + d 1 + 3 * d 3 + 2 * d 4 + d 5) = 6 := by omega
  rcases hwsplit with hwz | hws
  · -- the weight is 0: the only degree-three monomial of weight 0 is X2^3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (classifyWeight0 d hde hwz)))))))
  · -- the weight is 6
    exact classifyWeight6 d hde hws

#print axioms solution
