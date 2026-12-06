-- Prove2me | Definitions.hex_34.hex_88.Def_WeilConjectures_WeilAssembly
-- name    : WeilConjectures_WeilAssembly
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:59.979337+00:00
-- url     : https://prove2.me/theorems/3488c674-8411-58d9-9e7a-aa028a8ef6c1
-- title:
--   Assembly of the Weil conjectures: functional equation and symmetry of roots
-- statement:
--   For $q\neq0$ and $n$, `reflectRoot q n a` is $q^n/a$, an involution of $\mathbb C^\times$ (`reflectRoot_reflectRoot`, injective). `betaRoots` reflects the multisets of eigenvalues $\alpha_i$ of Frobenius on $H^i$ to those of degree $2n-i$. These are used to derive the functional equation of the zeta function (with sign $\varepsilon=\pm1$) and the symmetry $\alpha_{2n-i}=q^n/\alpha_i$ from the Riemann hypothesis and Poincaré duality.
-- source:
--   Deligne, La conjecture de Weil I, Publ. Math. IHÉS 43 (1974), §1; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_e4.Def_WeilConjectures_InverseRoots

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Assembly of the Weil conjectures: functional equation and symmetry of roots -/

open Polynomial

namespace WeilConjectures
section Assembly

open Classical

variable (q n : ℕ)

noncomputable def reflectRoot (a : ℂ) : ℂ := (q : ℂ) ^ n / a

theorem reflectRoot_reflectRoot (hq : q ≠ 0) (a : ℂ) :
    reflectRoot q n (reflectRoot q n a) = a := by
  unfold reflectRoot
  have : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp

theorem reflectRoot_injective (hq : q ≠ 0) : Function.Injective (reflectRoot q n) :=
  Function.LeftInverse.injective (reflectRoot_reflectRoot q n hq)

noncomputable def betaRoots (α : ℕ → Multiset ℂ) (i : ℕ) : Multiset ℂ :=
  if i = 0 then {1} else if i = 2 * n then {(q : ℂ) ^ n} else α i

noncomputable def oddRoots (α : ℕ → Multiset ℂ) : Multiset ℂ :=
  ∑ i ∈ (Finset.range (2 * n + 1)).filter Odd, betaRoots q n α i

noncomputable def evenRoots (α : ℕ → Multiset ℂ) : Multiset ℂ :=
  ∑ i ∈ (Finset.range (2 * n + 1)).filter Even, betaRoots q n α i

def DivisorSymm (α : ℕ → Multiset ℂ) : Prop :=
  (oddRoots q n α).map (reflectRoot q n) + evenRoots q n α =
    oddRoots q n α + (evenRoots q n α).map (reflectRoot q n)

def BetaSymm (α : ℕ → Multiset ℂ) : Prop :=
  ∀ j ≤ 2 * n, betaRoots q n α j = (betaRoots q n α (2 * n - j)).map (reflectRoot q n)

theorem betaRoots_of_mid (α : ℕ → Multiset ℂ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n - 1) :
    betaRoots q n α i = α i := by
  unfold betaRoots
  rw [if_neg (by omega), if_neg (by omega)]

theorem odd_two_mul_sub_iff {i : ℕ} (hi : i ≤ 2 * n) : Odd (2 * n - i) ↔ Odd i := by
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

theorem even_two_mul_sub_iff {i : ℕ} (hi : i ≤ 2 * n) : Even (2 * n - i) ↔ Even i := by
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem mem_filter_odd_reflect {i : ℕ} (hi : i ∈ (Finset.range (2 * n + 1)).filter Odd) :
    2 * n - i ∈ (Finset.range (2 * n + 1)).filter Odd := by
  rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by omega, (odd_two_mul_sub_iff n (by omega)).mpr hi.2⟩

theorem mem_filter_even_reflect {i : ℕ} (hi : i ∈ (Finset.range (2 * n + 1)).filter Even) :
    2 * n - i ∈ (Finset.range (2 * n + 1)).filter Even := by
  rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by omega, (even_two_mul_sub_iff n (by omega)).mpr hi.2⟩

theorem sum_reflect {M : Type*} [AddCommMonoid M] (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i ≤ 2 * n, P (2 * n - i) ↔ P i) (g : ℕ → M) :
    ∑ i ∈ (Finset.range (2 * n + 1)).filter P, g (2 * n - i) =
      ∑ i ∈ (Finset.range (2 * n + 1)).filter P, g i := by
  refine Finset.sum_nbij' (fun i ↦ 2 * n - i) (fun i ↦ 2 * n - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, (hP i (by omega)).mpr hi.2⟩
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, (hP i (by omega)).mpr hi.2⟩
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · intro i _
    rfl

theorem prod_reflect {M : Type*} [CommMonoid M] (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i ≤ 2 * n, P (2 * n - i) ↔ P i) (g : ℕ → M) :
    ∏ i ∈ (Finset.range (2 * n + 1)).filter P, g (2 * n - i) =
      ∏ i ∈ (Finset.range (2 * n + 1)).filter P, g i :=
  sum_reflect (M := Additive M) n P hP g

theorem filter_finset_sum {ι α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset ι)
    (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

theorem map_finset_sum {ι α β : Type*} (g : α → β) (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) f s

theorem weight_injective (hq : 1 < q) {i j : ℕ}
    (h : (q : ℝ) ^ ((i : ℝ) / 2) = (q : ℝ) ^ ((j : ℝ) / 2)) : i = j := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := (Real.rpow_le_rpow_left_iff hq').mp h.le
  have h2 := (Real.rpow_le_rpow_left_iff hq').mp h.ge
  have : (i : ℝ) = j := by linarith
  exact_mod_cast this

variable {q n}

theorem norm_betaRoots (α : ℕ → Multiset ℂ)
    (hw : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → ∀ a ∈ α i, ‖a‖ = (q : ℝ) ^ ((i : ℝ) / 2))
    {i : ℕ} (hi : i ≤ 2 * n) {a : ℂ} (ha : a ∈ betaRoots q n α i) :
    ‖a‖ = (q : ℝ) ^ ((i : ℝ) / 2) := by
  unfold betaRoots at ha
  split_ifs at ha with h0 h2
  · subst h0
    rw [Multiset.mem_singleton.mp ha]
    simp
  · subst h2
    rw [Multiset.mem_singleton.mp ha, norm_pow, Complex.norm_natCast]
    rw [show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  · exact hw i (by omega) (by omega) a ha

theorem norm_reflect_betaRoots (hq : 1 < q) (α : ℕ → Multiset ℂ)
    (hw : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → ∀ a ∈ α i, ‖a‖ = (q : ℝ) ^ ((i : ℝ) / 2))
    {i : ℕ} (hi : i ≤ 2 * n) {b : ℂ} (hb : b ∈ (betaRoots q n α i).map (reflectRoot q n)) :
    ‖b‖ = (q : ℝ) ^ (((2 * n - i : ℕ) : ℝ) / 2) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [reflectRoot, norm_div, norm_pow, Complex.norm_natCast, norm_betaRoots α hw hi ha,
    Nat.cast_sub hi, ← Real.rpow_natCast, ← Real.rpow_sub hq0]
  congr 1
  push_cast
  ring

theorem betaSymm_of_weights (hq : 1 < q) (α : ℕ → Multiset ℂ)
    (hw : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → ∀ a ∈ α i, ‖a‖ = (q : ℝ) ^ ((i : ℝ) / 2))
    (hsym : DivisorSymm q n α) : BetaSymm q n α := by
  intro j hj
  set w : ℝ := (q : ℝ) ^ ((j : ℝ) / 2)

  have hβ : ∀ i ≤ 2 * n, (betaRoots q n α i).filter (fun a ↦ ‖a‖ = w) =
      if i = j then betaRoots q n α i else 0 := by
    intro i hi
    split_ifs with hij
    · subst hij
      exact Multiset.filter_eq_self.mpr fun a ha ↦ norm_betaRoots α hw hi ha
    · refine Multiset.filter_eq_nil.mpr fun a ha h ↦ hij (weight_injective q hq ?_)
      rw [← norm_betaRoots α hw hi ha, h]
  have hσ : ∀ i ≤ 2 * n,
      ((betaRoots q n α i).map (reflectRoot q n)).filter (fun a ↦ ‖a‖ = w) =
        if i = 2 * n - j then (betaRoots q n α i).map (reflectRoot q n) else 0 := by
    intro i hi
    split_ifs with hij
    · refine Multiset.filter_eq_self.mpr fun b hb ↦ ?_
      rw [norm_reflect_betaRoots hq α hw hi hb, show 2 * n - i = j by omega]
    · refine Multiset.filter_eq_nil.mpr fun b hb h ↦ hij ?_
      have := weight_injective q hq ((norm_reflect_betaRoots hq α hw hi hb).symm.trans h)
      omega
  have hF := congrArg (Multiset.filter fun a ↦ ‖a‖ = w) hsym
  simp only [DivisorSymm, oddRoots, evenRoots, Multiset.filter_add, map_finset_sum,
    filter_finset_sum] at hF
  rw [Finset.sum_congr rfl fun i hi ↦ hσ i (by simp at hi; omega),
    Finset.sum_congr rfl fun i hi ↦ hβ i (by simp at hi; omega),
    Finset.sum_congr rfl fun i hi ↦ hβ i (by simp at hi; omega),
    Finset.sum_congr rfl fun i hi ↦ hσ i (by simp at hi; omega)] at hF
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_range] at hF
  rcases Nat.even_or_odd j with he | ho
  · have he' : Even (2 * n - j) := (even_two_mul_sub_iff n hj).mpr he
    have ho' : ¬ Odd (2 * n - j) := Nat.not_odd_iff_even.mpr he'
    have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr he
    simp only [ho', hno, he, he', and_false, if_false, zero_add, add_zero, true_and,
      show j < 2 * n + 1 by omega, show 2 * n - j < 2 * n + 1 by omega] at hF
    exact hF
  · have ho' : Odd (2 * n - j) := (odd_two_mul_sub_iff n hj).mpr ho
    have he' : ¬ Even (2 * n - j) := Nat.not_even_iff_odd.mpr ho'
    have hne : ¬ Even j := Nat.not_even_iff_odd.mpr ho
    simp only [ho', hne, ho, he', and_false, if_false, zero_add, add_zero, true_and,
      show j < 2 * n + 1 by omega, show 2 * n - j < 2 * n + 1 by omega] at hF
    exact hF.symm

theorem betaSymm_of_alphaSymm (hq : q ≠ 0) (α : ℕ → Multiset ℂ)
    (hα : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → α (2 * n - i) = (α i).map (reflectRoot q n)) :
    BetaSymm q n α := by
  intro j hj
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [betaRoots, reflectRoot]
    · simp [betaRoots, reflectRoot, show 2 * n ≠ 0 by omega, hqn]
  · rcases eq_or_lt_of_le hj with rfl | hjlt
    · simp [betaRoots, reflectRoot, show 2 * n ≠ 0 by omega]
    · rw [betaRoots_of_mid q n α hj0 (by omega), betaRoots_of_mid q n α (by omega) (by omega)]
      have := hα (2 * n - j) (by omega) (by omega)
      rwa [show 2 * n - (2 * n - j) = j by omega] at this

theorem map_reflect_betaRoots (hq : q ≠ 0) {α : ℕ → Multiset ℂ} (h : BetaSymm q n α) {i : ℕ}
    (hi : i ≤ 2 * n) :
    (betaRoots q n α i).map (reflectRoot q n) = betaRoots q n α (2 * n - i) := by
  rw [h (2 * n - i) (by omega), show 2 * n - (2 * n - i) = i by omega]

theorem divisorSymm_of_betaSymm (hq : q ≠ 0) {α : ℕ → Multiset ℂ} (h : BetaSymm q n α) :
    DivisorSymm q n α := by
  have hodd : (oddRoots q n α).map (reflectRoot q n) = oddRoots q n α := by
    rw [oddRoots, map_finset_sum, Finset.sum_congr rfl fun i hi ↦
      map_reflect_betaRoots hq h (by simp at hi; omega)]
    exact sum_reflect n Odd (fun i hi ↦ odd_two_mul_sub_iff n hi) _
  have heven : (evenRoots q n α).map (reflectRoot q n) = evenRoots q n α := by
    rw [evenRoots, map_finset_sum, Finset.sum_congr rfl fun i hi ↦
      map_reflect_betaRoots hq h (by simp at hi; omega)]
    exact sum_reflect n Even (fun i hi ↦ even_two_mul_sub_iff n hi) _
  rw [DivisorSymm, hodd, heven]

noncomputable def invRoots (A : ℤ[X]) : Multiset ℂ := (A.map (Int.castRingHom ℂ)).reverse.roots

variable (q n) in

def Factors (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ) : Prop :=
  ∀ i ≤ 2 * n, (P i).map (Int.castRingHom ℂ) =
      ((betaRoots q n α i).map fun a ↦ 1 - C a * X).prod ∧ ∀ a ∈ betaRoots q n α i, a ≠ 0

variable (q n) in
theorem factors_of (hq : q ≠ 0) (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ)
    (h0 : P 0 = 1 - Polynomial.X) (h2n : P (2 * n) = 1 - C ((q : ℤ) ^ n) * Polynomial.X)
    (hfac : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 →
      (P i).map (Int.castRingHom ℂ) = ((α i).map fun a ↦ 1 - C a * Polynomial.X).prod ∧
        ∀ a ∈ α i, a ≠ 0) :
    Factors q n P α := by
  intro i hi
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [betaRoots, h0]
  · rcases eq_or_lt_of_le hi with rfl | hilt
    · simp [betaRoots, show 2 * n ≠ 0 by omega, h2n, hqn]
    · rw [betaRoots_of_mid q n α hi0 (by omega)]
      exact hfac i hi0 (by omega)

theorem reverse_roots_of_prod {p : ℂ[X]} {β : Multiset ℂ}
    (hp : p = (β.map fun a ↦ 1 - C a * X).prod) (hβ : ∀ a ∈ β, a ≠ 0) :
    p.reverse.roots = β := by
  have h0 : p.coeff 0 = 1 := by
    rw [hp, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      simp
  have hroots : p.roots = β.map (·⁻¹) := by
    have hlin : ∀ a ∈ β, (1 - C a * X : ℂ[X]) = C (-a) * X - C (-1) := by
      intro a _
      simp only [C_neg, C_1]
      ring
    rw [hp, Multiset.map_congr rfl hlin, roots_multiset_prod, Multiset.bind_map]
    · refine (Multiset.bind_congr fun a ha ↦ ?_).trans (Multiset.bind_singleton _ _)
      rw [roots_C_mul_X_sub_C _ (neg_ne_zero.mpr (hβ a ha))]
      simp
    · rw [Multiset.mem_map]
      rintro ⟨a, ha, h⟩
      have := congrArg (coeff · 1) h
      simp [coeff_one] at this
      exact hβ a ha this
  have := (roots_eq_map_inv_roots_reverse h0).symm.trans hroots
  exact Multiset.map_injective inv_injective this

theorem invRoots_prod (s : Finset ℕ) (P : ℕ → ℤ[X]) (hP : ∀ i ∈ s, (P i).coeff 0 = 1) :
    invRoots (∏ i ∈ s, P i) = ∑ i ∈ s, invRoots (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [invRoots, reverse_one']
  | insert a s ha ih =>
    have hPa : (P a).map (Int.castRingHom ℂ) ≠ 0 := by
      intro h
      have := congrArg (coeff · 0) h
      simp [coeff_map, hP a (Finset.mem_insert_self a s)] at this
    have hs : (∏ i ∈ s, P i).map (Int.castRingHom ℂ) ≠ 0 := by
      rw [Polynomial.map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi h ↦ by
        have := congrArg (coeff · 0) h
        simp [coeff_map, hP i (Finset.mem_insert_of_mem hi)] at this
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi),
      invRoots, invRoots, invRoots, Polynomial.map_mul, reverse_mul_of_domain, roots_mul]
    exact mul_ne_zero (by simpa [reverse_eq_zero] using hPa) (by simpa [reverse_eq_zero] using hs)

theorem coeff_zero_of_factors {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (h : Factors q n P α)
    {i : ℕ} (hi : i ≤ 2 * n) : (P i).coeff 0 = 1 := by
  have h1 := congrArg (coeff · 0) (h i hi).1
  simp only [coeff_map, eq_intCast] at h1
  conv_rhs at h1 => rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
  rw [Multiset.prod_eq_one fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    simp] at h1
  exact_mod_cast h1

theorem invRoots_odd {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (h : Factors q n P α) :
    invRoots (∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, P i) = oddRoots q n α := by
  rw [invRoots_prod _ _ fun i hi ↦ coeff_zero_of_factors h (by simp at hi; omega), oddRoots]
  exact Finset.sum_congr rfl fun i hi ↦
    reverse_roots_of_prod (h i (by simp at hi; omega)).1 (h i (by simp at hi; omega)).2

theorem invRoots_even {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (h : Factors q n P α) :
    invRoots (∏ i ∈ (Finset.range (2 * n + 1)).filter Even, P i) = evenRoots q n α := by
  rw [invRoots_prod _ _ fun i hi ↦ coeff_zero_of_factors h (by simp at hi; omega), evenRoots]
  exact Finset.sum_congr rfl fun i hi ↦
    reverse_roots_of_prod (h i (by simp at hi; omega)).1 (h i (by simp at hi; omega)).2

theorem map_ne_zero_of_coeff_zero {A : ℤ[X]} (hA : A.coeff 0 = 1) :
    A.map (Int.castRingHom ℂ) ≠ 0 := by
  intro h
  have := congrArg (coeff · 0) h
  simp [coeff_map, hA] at this

theorem invRoots_mul {A B : ℤ[X]} (hA : A.coeff 0 = 1) (hB : B.coeff 0 = 1) :
    invRoots (A * B) = invRoots A + invRoots B := by
  rw [invRoots, invRoots, invRoots, Polynomial.map_mul, reverse_mul_of_domain, roots_mul]
  exact mul_ne_zero (by simpa [reverse_eq_zero] using map_ne_zero_of_coeff_zero hA)
    (by simpa [reverse_eq_zero] using map_ne_zero_of_coeff_zero hB)

noncomputable abbrev toSeries (A : ℤ[X]) : PowerSeries ℚ :=
  ((A.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ)

theorem toSeries_mul (A B : ℤ[X]) : toSeries (A * B) = toSeries A * toSeries B := by
  simp [toSeries, Polynomial.map_mul, Polynomial.coe_mul]

theorem toSeries_prod (s : Finset ℕ) (P : ℕ → ℤ[X]) :
    toSeries (∏ i ∈ s, P i) = ∏ i ∈ s, toSeries (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [toSeries]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toSeries_mul, ih]

theorem toSeries_injective : Function.Injective toSeries := by
  intro A B h
  have h1 : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ) := Polynomial.coe_inj.mp h
  exact Polynomial.map_injective _ (RingHom.injective_int _) h1

theorem invRoots_cross {Z : PowerSeries ℚ} {A₁ B₁ A₂ B₂ : ℤ[X]} (hA₁ : A₁.coeff 0 = 1)
    (hB₁ : B₁.coeff 0 = 1) (hA₂ : A₂.coeff 0 = 1) (hB₂ : B₂.coeff 0 = 1)
    (h₁ : Z * toSeries B₁ = toSeries A₁) (h₂ : Z * toSeries B₂ = toSeries A₂) :
    invRoots A₁ + invRoots B₂ = invRoots A₂ + invRoots B₁ := by
  have h : A₁ * B₂ = A₂ * B₁ := toSeries_injective (by
    rw [toSeries_mul, toSeries_mul, ← h₁, ← h₂]
    ring)
  rw [← invRoots_mul hA₁ hB₂, ← invRoots_mul hA₂ hB₁, h]

theorem divisor_transfer {σ : ℂ → ℂ} (hσ : Function.Involutive σ) {a₁ b₁ a₂ b₂ : Multiset ℂ}
    (h₁ : a₁.map σ + b₁ = a₁ + b₁.map σ) (h : a₁ + b₂ = a₂ + b₁) :
    a₂.map σ + b₂ = a₂ + b₂.map σ := by
  have key : ∀ (s : Multiset ℂ) (y : ℂ), (s.map σ).count y = s.count (σ y) := fun s y ↦ by
    conv_lhs => rw [← hσ y]
    exact Multiset.count_map_eq_count' σ s hσ.injective (σ y)
  ext x
  have e1 := congrArg (Multiset.count x) h₁
  have e2 := congrArg (Multiset.count x) h
  have e3 := congrArg (Multiset.count (σ x)) h
  simp only [Multiset.count_add, key] at e1 e2 e3 ⊢
  omega

variable (q n) in

def ZetaDivisorSymm (Z : PowerSeries ℚ) : Prop :=
  ∃ A B : ℤ[X], A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧ Z * toSeries B = toSeries A ∧
    (invRoots A).map (reflectRoot q n) + invRoots B = invRoots A + (invRoots B).map (reflectRoot q n)

theorem coeff_zero_prod_of_factors {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (h : Factors q n P α)
    (S : ℕ → Prop) [DecidablePred S] :
    (∏ i ∈ (Finset.range (2 * n + 1)).filter S, P i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_eq_one fun i hi ↦ by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_of_factors h (by simp at hi; omega)]

theorem divisorSymm_of_zetaDivisorSymm (hq : q ≠ 0) {Z : PowerSeries ℚ} {P : ℕ → ℤ[X]}
    {α : ℕ → Multiset ℂ} (hF : Factors q n P α)
    (hZ : Z * ∏ i ∈ (Finset.range (2 * n + 1)).filter Even, toSeries (P i) =
      ∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, toSeries (P i))
    (hsym : ZetaDivisorSymm q n Z) : DivisorSymm q n α := by
  obtain ⟨A, B, hA, hB, hAB, hs⟩ := hsym
  rw [← toSeries_prod, ← toSeries_prod] at hZ
  have hc := invRoots_cross hA hB (coeff_zero_prod_of_factors hF Odd)
    (coeff_zero_prod_of_factors hF Even) hAB hZ
  rw [invRoots_odd hF, invRoots_even hF] at hc
  exact divisor_transfer (reflectRoot_reflectRoot q n hq) hs hc

theorem zetaDivisorSymm_of_betaSymm (hq : q ≠ 0) {Z : PowerSeries ℚ} {P : ℕ → ℤ[X]}
    {α : ℕ → Multiset ℂ} (hF : Factors q n P α)
    (hZ : Z * ∏ i ∈ (Finset.range (2 * n + 1)).filter Even, toSeries (P i) =
      ∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, toSeries (P i))
    (hB : BetaSymm q n α) : ZetaDivisorSymm q n Z := by
  refine ⟨_, _, coeff_zero_prod_of_factors hF Odd, coeff_zero_prod_of_factors hF Even,
    by rw [toSeries_prod, toSeries_prod]; exact hZ, ?_⟩
  rw [invRoots_odd hF, invRoots_even hF]
  exact divisorSymm_of_betaSymm hq hB

theorem aeval_eq_prod {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α) {i : ℕ}
    (hi : i ≤ 2 * n) (x : ℂ) :
    aeval x (P i) = ((betaRoots q n α i).map fun a ↦ 1 - a * x).prod := by
  rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, (hF i hi).1, eval_multiset_prod,
    Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ ↦ by simp

theorem prod_one_sub_mul_inv (hq : q ≠ 0) {β : Multiset ℂ} (hβ : ∀ a ∈ β, a ≠ 0) {t : ℂ}
    (ht : t ≠ 0) :
    (β.map fun a ↦ 1 - a * ((q : ℂ) ^ n * t)⁻¹).prod =
      (β.map fun a ↦ -a).prod * ((q : ℂ) ^ n * t)⁻¹ ^ β.card *
        (β.map fun a ↦ 1 - reflectRoot q n a * t).prod := by
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  induction β using Multiset.induction_on with
  | empty => simp
  | cons a β ih =>
    have ha : a ≠ 0 := hβ a (Multiset.mem_cons_self a β)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      ih fun b hb ↦ hβ b (Multiset.mem_cons_of_mem hb), reflectRoot]
    field_simp
    ring

theorem aeval_inv_eq (hq : q ≠ 0) {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α)
    (hB : BetaSymm q n α) {i : ℕ} (hi : i ≤ 2 * n) {t : ℂ} (ht : t ≠ 0) :
    aeval (((q : ℂ) ^ n * t)⁻¹) (P i) =
      ((betaRoots q n α i).map fun a ↦ -a).prod * ((q : ℂ) ^ n * t)⁻¹ ^ (betaRoots q n α i).card *
        aeval t (P (2 * n - i)) := by
  rw [aeval_eq_prod hF hi, prod_one_sub_mul_inv hq (hF i hi).2 ht, aeval_eq_prod hF (by omega),
    ← map_reflect_betaRoots hq hB hi, Multiset.map_map]
  rfl

theorem natDegree_eq_card {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α) {i : ℕ}
    (hi : i ≤ 2 * n) : (P i).natDegree = (betaRoots q n α i).card := by
  have hlin : ∀ a : ℂ, (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 := fun a ↦ by
    simp only [C_neg, C_1]
    ring
  rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)), (hF i hi).1,
    natDegree_multiset_prod _ (fun h ↦ ?_), Multiset.map_map]
  · rw [Multiset.map_congr rfl (g := fun _ ↦ 1) ?_, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one]
    intro a ha
    simp only [Function.comp_apply]
    rw [hlin, natDegree_linear (neg_ne_zero.mpr ((hF i hi).2 a ha))]
  · obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
    have := congrArg (coeff · 0) h0
    simp at this

theorem prod_neg_mul_reflect (hq : q ≠ 0) {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ}
    (hF : Factors q n P α) (hB : BetaSymm q n α) {i : ℕ} (hi : i ≤ 2 * n) :
    ((betaRoots q n α i).map fun a ↦ -a).prod *
        ((betaRoots q n α (2 * n - i)).map fun a ↦ -a).prod =
      ((q : ℂ) ^ n) ^ (betaRoots q n α i).card := by
  rw [← map_reflect_betaRoots hq hB hi, Multiset.map_map, ← Multiset.prod_map_mul,
    Multiset.map_congr rfl (g := fun _ ↦ (q : ℂ) ^ n), Multiset.map_const', Multiset.prod_replicate]
  intro a ha
  have := (hF i hi).2 a ha
  simp only [Function.comp_apply, reflectRoot]
  field_simp

variable (n) in

def chi (P : ℕ → ℤ[X]) : ℤ := ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ)

theorem chi_eq {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α) :
    chi n P = (∑ i ∈ (Finset.range (2 * n + 1)).filter Even, ((betaRoots q n α i).card : ℤ)) -
      ∑ i ∈ (Finset.range (2 * n + 1)).filter Odd, ((betaRoots q n α i).card : ℤ) := by
  rw [chi, ← Finset.sum_filter_add_sum_filter_not _ Even]
  have hodd : (Finset.range (2 * n + 1)).filter (fun i ↦ ¬ Even i) =
      (Finset.range (2 * n + 1)).filter Odd :=
    Finset.filter_congr fun i _ ↦ Nat.not_even_iff_odd
  rw [hodd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [hi.2.neg_one_pow, one_mul, natDegree_eq_card hF (by omega)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [hi.2.neg_one_pow, neg_one_mul, natDegree_eq_card hF (by omega)]

theorem prod_aeval_inv (hq : q ≠ 0) {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α)
    (hB : BetaSymm q n α) (S : ℕ → Prop) [DecidablePred S] (hS : ∀ i ≤ 2 * n, S (2 * n - i) ↔ S i)
    {t : ℂ} (ht : t ≠ 0) :
    ∏ i ∈ (Finset.range (2 * n + 1)).filter S, aeval (((q : ℂ) ^ n * t)⁻¹) (P i) =
      (∏ i ∈ (Finset.range (2 * n + 1)).filter S, ((betaRoots q n α i).map fun a ↦ -a).prod) *
        ((q : ℂ) ^ n * t)⁻¹ ^ (∑ i ∈ (Finset.range (2 * n + 1)).filter S, (betaRoots q n α i).card) *
        ∏ i ∈ (Finset.range (2 * n + 1)).filter S, aeval t (P i) := by
  rw [Finset.prod_congr rfl fun i hi ↦ aeval_inv_eq hq hF hB (by simp at hi; omega) ht,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    prod_reflect n S hS (fun i ↦ aeval t (P i))]

theorem sq_prod_neg (hq : q ≠ 0) {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ} (hF : Factors q n P α)
    (hB : BetaSymm q n α) (S : ℕ → Prop) [DecidablePred S] (hS : ∀ i ≤ 2 * n, S (2 * n - i) ↔ S i) :
    (∏ i ∈ (Finset.range (2 * n + 1)).filter S, ((betaRoots q n α i).map fun a ↦ -a).prod) ^ 2 =
      ((q : ℂ) ^ n) ^ (∑ i ∈ (Finset.range (2 * n + 1)).filter S, (betaRoots q n α i).card) := by
  rw [sq]
  conv_lhs => arg 2; rw [← prod_reflect n S hS (fun i ↦ ((betaRoots q n α i).map fun a ↦ -a).prod)]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi ↦ prod_neg_mul_reflect hq hF hB (by simp at hi; omega)

theorem sq_const_eq {u co ce : ℂ} {A B : ℕ} {χ : ℤ} (hu : u ≠ 0) (hco : co ^ 2 = u ^ A)
    (hce : ce ^ 2 = u ^ B) (hχ : χ = (B : ℤ) - A) : (co / ce * u ^ χ) ^ 2 = u ^ χ := by
  rw [mul_pow, div_pow, hco, hce, ← zpow_natCast u A, ← zpow_natCast u B, ← zpow_sub₀ hu,
    ← zpow_natCast (u ^ χ) 2, ← zpow_mul, ← zpow_add₀ hu]
  congr 1
  rw [hχ]
  push_cast
  ring

theorem functional_equation_of_betaSymm (hq : 1 < q) {P : ℕ → ℤ[X]} {α : ℕ → Multiset ℂ}
    (hF : Factors q n P α) (hB : BetaSymm q n α) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℂ, t ≠ 0 →
        (∏ i ∈ (Finset.range (2 * n + 1)).filter Even, aeval t (P i)) ≠ 0 →
        (∏ i ∈ (Finset.range (2 * n + 1)).filter Even,
            aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) ≠ 0 →
        (∏ i ∈ (Finset.range (2 * n + 1)).filter Odd,
              aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) /
            (∏ i ∈ (Finset.range (2 * n + 1)).filter Even,
              aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) =
          ε * (((q : ℝ) ^ ((n : ℝ) *
              ((∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ) : ℤ) : ℝ)
                / 2) : ℝ) : ℂ) *
            t ^ (∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ)) *
            ((∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, aeval t (P i)) /
              (∏ i ∈ (Finset.range (2 * n + 1)).filter Even, aeval t (P i))) := by
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hu0 : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hqC

  obtain ⟨co, hco_def⟩ : ∃ c : ℂ,
      c = ∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, ((betaRoots q n α i).map fun a ↦ -a).prod :=
    ⟨_, rfl⟩
  obtain ⟨ce, hce_def⟩ : ∃ c : ℂ,
      c = ∏ i ∈ (Finset.range (2 * n + 1)).filter Even, ((betaRoots q n α i).map fun a ↦ -a).prod :=
    ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ m : ℕ,
      m = ∑ i ∈ (Finset.range (2 * n + 1)).filter Odd, (betaRoots q n α i).card := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ m : ℕ,
      m = ∑ i ∈ (Finset.range (2 * n + 1)).filter Even, (betaRoots q n α i).card := ⟨_, rfl⟩
  have hχ : chi n P = (B : ℤ) - A := by
    rw [chi_eq hF, hA_def, hB_def]
    push_cast
    rfl
  have hco : co ^ 2 = ((q : ℂ) ^ n) ^ A := by
    rw [hco_def, hA_def]
    exact sq_prod_neg hq0 hF hB Odd (fun i hi ↦ odd_two_mul_sub_iff n hi)
  have hce : ce ^ 2 = ((q : ℂ) ^ n) ^ B := by
    rw [hce_def, hB_def]
    exact sq_prod_neg hq0 hF hB Even (fun i hi ↦ even_two_mul_sub_iff n hi)
  have hce0 : ce ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hce
    exact pow_ne_zero _ hu0 hce.symm
  have hchi : (∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ)) = chi n P :=
    rfl
  rw [hchi]
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (q : ℝ) ^ ((n : ℝ) * ((chi n P : ℤ) : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hr_def]
  have hr0 : (r : ℂ) ≠ 0 := by
    have : 0 < r := hr_def ▸ Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < q by omega)) _
    exact_mod_cast this.ne'
  have hr2 : (r : ℂ) ^ 2 = ((q : ℂ) ^ n) ^ chi n P := by
    have hreal : r ^ 2 = (q : ℝ) ^ ((n : ℤ) * chi n P) := by
      rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simp only [Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_natCast] at this
    rw [this, zpow_mul, zpow_natCast]
  have hK : (co / ce * ((q : ℂ) ^ n) ^ chi n P) ^ 2 = (r : ℂ) ^ 2 := by
    rw [hr2]
    exact sq_const_eq hu0 hco hce hχ
  have hε := sq_eq_sq_iff_eq_or_eq_neg.mp hK
  refine ⟨(co / ce * ((q : ℂ) ^ n) ^ chi n P) / r, ?_, fun t ht _ _ ↦ ?_⟩
  · rcases hε with h | h
    · left; rw [h, div_self hr0]
    · right; rw [h, neg_div, div_self hr0]
  · have ho := prod_aeval_inv hq0 hF hB Odd (fun i hi ↦ odd_two_mul_sub_iff n hi) ht
    have he := prod_aeval_inv hq0 hF hB Even (fun i hi ↦ even_two_mul_sub_iff n hi) ht
    rw [← hco_def, ← hA_def] at ho
    rw [← hce_def, ← hB_def] at he
    rw [ho, he, div_mul_cancel₀ _ hr0]
    have hut : (q : ℂ) ^ n * t ≠ 0 := mul_ne_zero hu0 ht
    have hpow : ((q : ℂ) ^ n * t)⁻¹ ^ A / ((q : ℂ) ^ n * t)⁻¹ ^ B = ((q : ℂ) ^ n * t) ^ chi n P := by
      rw [inv_pow, inv_pow, inv_div_inv, hχ, zpow_sub₀ hut, zpow_natCast, zpow_natCast]
    rw [mul_div_mul_comm, mul_div_mul_comm, hpow, mul_zpow]
    ring

variable (n) in

def ZetaFactConcl (Z : PowerSeries ℚ) (P : ℕ → ℤ[X]) : Prop :=
  Z * (∏ i ∈ (Finset.range (2 * n + 1)).filter Even,
      ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) =
    ∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)

variable (n) in

def FactorConcl (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 2 * n - 1 →
    (P i).map (Int.castRingHom ℂ) = ((α i).map fun a => 1 - C a * Polynomial.X).prod ∧
    ∀ a ∈ α i, a ≠ 0

variable (q n) in

def FunEqConcl (P : ℕ → ℤ[X]) : Prop :=
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    ∀ t : ℂ, t ≠ 0 →
      (∏ i ∈ (Finset.range (2 * n + 1)).filter Even, aeval t (P i)) ≠ 0 →
      (∏ i ∈ (Finset.range (2 * n + 1)).filter Even,
          aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) ≠ 0 →
      (∏ i ∈ (Finset.range (2 * n + 1)).filter Odd,
            aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) /
          (∏ i ∈ (Finset.range (2 * n + 1)).filter Even,
            aeval (((q : ℂ) ^ n * t)⁻¹) (P i)) =
        ε * (((q : ℝ) ^ ((n : ℝ) *
            ((∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ) : ℤ) : ℝ)
              / 2) : ℝ) : ℂ) *
          t ^ (∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * ((P i).natDegree : ℤ)) *
          ((∏ i ∈ (Finset.range (2 * n + 1)).filter Odd, aeval t (P i)) /
            (∏ i ∈ (Finset.range (2 * n + 1)).filter Even, aeval t (P i)))

variable (q n) in
def AlphaSymmConcl (α : ℕ → Multiset ℂ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → α (2 * n - i) = (α i).map fun a => (q : ℂ) ^ n / a

variable (q n) in
def WeightConcl (α : ℕ → Multiset ℂ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → ∀ a ∈ α i, ‖a‖ = (q : ℝ) ^ ((i : ℝ) / 2)

variable (q n) in

def RHConcl (Z : PowerSeries ℚ) (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ) : Prop :=
  ZetaFactConcl n Z P ∧ P 0 = 1 - Polynomial.X ∧ P (2 * n) = 1 - C ((q : ℤ) ^ n) * Polynomial.X ∧
    FactorConcl n P α ∧ WeightConcl q n α

variable (q n) in

def FEConcl (Z : PowerSeries ℚ) (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ) : Prop :=
  ZetaFactConcl n Z P ∧ P 0 = 1 - Polynomial.X ∧ P (2 * n) = 1 - C ((q : ℤ) ^ n) * Polynomial.X ∧
    FactorConcl n P α ∧ FunEqConcl q n P ∧ AlphaSymmConcl q n α

variable (q n) in

def WeilConcl (Z : PowerSeries ℚ) (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ) : Prop :=
  ZetaFactConcl n Z P ∧ P 0 = 1 - Polynomial.X ∧ P (2 * n) = 1 - C ((q : ℤ) ^ n) * Polynomial.X ∧
    FactorConcl n P α ∧ FunEqConcl q n P ∧ AlphaSymmConcl q n α ∧ WeightConcl q n α

theorem zetaDivisorSymm_of_fe (hq : q ≠ 0) {Z : PowerSeries ℚ} {P : ℕ → ℤ[X]}
    {α : ℕ → Multiset ℂ} (h : FEConcl q n Z P α) : ZetaDivisorSymm q n Z := by
  obtain ⟨hZ, h0, h2n, hfac, -, hsym⟩ := h
  exact zetaDivisorSymm_of_betaSymm hq (factors_of q n hq P α h0 h2n hfac) hZ
    (betaSymm_of_alphaSymm hq α hsym)

theorem weil_of_rh_of_zetaDivisorSymm (hq : 1 < q) {Z : PowerSeries ℚ} {P : ℕ → ℤ[X]}
    {α : ℕ → Multiset ℂ} (h : RHConcl q n Z P α) (hsym : ZetaDivisorSymm q n Z) :
    WeilConcl q n Z P α := by
  have hq0 : q ≠ 0 := by omega
  obtain ⟨hZ, h0, h2n, hfac, hw⟩ := h
  have hF := factors_of q n hq0 P α h0 h2n hfac
  have hD := divisorSymm_of_zetaDivisorSymm hq0 hF hZ hsym
  have hB := betaSymm_of_weights hq α hw hD
  refine ⟨hZ, h0, h2n, hfac, functional_equation_of_betaSymm hq hF hB, ?_, hw⟩
  intro i h1 h2
  have := hB (2 * n - i) (by omega)
  rwa [betaRoots_of_mid q n α (by omega) (by omega), show 2 * n - (2 * n - i) = i by omega,
    betaRoots_of_mid q n α h1 h2] at this

theorem weil_of_rh_of_fe (hq : 1 < q) {Z : PowerSeries ℚ}
    (hRH : ∃ (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ), RHConcl q n Z P α)
    (hFE : ∃ (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ), FEConcl q n Z P α) :
    ∃ (P : ℕ → ℤ[X]) (α : ℕ → Multiset ℂ), WeilConcl q n Z P α := by
  obtain ⟨P, α, h⟩ := hRH
  obtain ⟨P', α', h'⟩ := hFE
  exact ⟨P, α, weil_of_rh_of_zetaDivisorSymm hq h (zetaDivisorSymm_of_fe (by omega) h')⟩

end Assembly

end WeilConjectures


