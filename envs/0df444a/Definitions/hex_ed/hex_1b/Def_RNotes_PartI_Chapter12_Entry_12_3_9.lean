-- Prove2me | Definitions.hex_ed.hex_1b.Def_RNotes_PartI_Chapter12_Entry_12_3_9
-- name    : RNotes_PartI_Chapter12_Entry_12_3_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:37.01011+00:00
-- url     : https://prove2.me/theorems/ed1b1e43-fc2a-5282-98e2-ceb84ee0227d
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_9
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_9 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.9 (lost notebook p. 5)

Printed page 272, one-based PDF page 275, display (12.3.20).

Verbatim: *For `a ≠ 0`,*
~~~text
 (1 + 1/a) ∑_{n=0}^{∞} (-q;q)_{2n} q^{n+1} / ((aq;q^2)_{n+1} (q/a;q^2)_{n+1})
   = 1/φ(-q) ∑_{n=0}^{∞} (-1)^n ( q^{(n+1)^2}/(1 - aq^{2n+1}) + q^{(n+1)^2}/(a - q^{2n+1}) ).
~~~
Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0`, `a ≠ 0`, and
`a ∉ {q^{2k+1} : k ∈ ℤ}` (exactly: no denominator vanishes).

Numerical check (mpmath, 40 digits, 3 complex points): residuals `< 1e-40`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_9

open RNotes RNotes.PartI.Chapter12.PF

/-- Domain of (12.3.20). -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ q ^ (2 * k + 1)


open Filter Topology
open scoped BigOperators

noncomputable section

private abbrev Q (q : ℂ) : ℂ := q ^ 2
private abbrev E (q : ℂ) (n : ℕ) : ℂ := poch (Q q) (Q q) n
private def x (q : ℂ) (j : ℕ) : ℂ := q * (Q q) ^ j
private def node (z : ℂ) : ℂ := z + z⁻¹
private def d (a z : ℂ) : ℂ := (1 - a * z) * (1 - z / a)
private def pairTerm (q a : ℂ) (j : ℕ) : ℂ :=
  1 / (1 - a * x q j) + 1 / (a - x q j)

private def weight (q : ℂ) (n : ℕ) : ℂ :=
  poch (-q) (Q q) n * poch (-(Q q)) (Q q) n * q ^ (n + 1)

private def coeff (q : ℂ) (n j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ (j * (j + 1)) * (1 + x q j) /
    (E q (n - j) * E q (n + j + 1))

private lemma Q_disk {q : ℂ} (hq : ‖q‖ < 1) : ‖Q q‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private lemma x_pow (q : ℂ) (j : ℕ) : x q j = q ^ (2 * j + 1) := by
  change q * (q ^ 2) ^ j = q ^ (2 * j + 1)
  rw [pow_succ q (2 * j), pow_mul]
  ring

private lemma x_ne {q : ℂ} (hq0 : q ≠ 0) (j : ℕ) : x q j ≠ 0 := by
  rw [x_pow]
  exact pow_ne_zero _ hq0

private lemma x_disk {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : ‖x q j‖ < 1 := by
  rw [x_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private lemma x_injective {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Function.Injective (x q) := by
  intro i j hij
  have he : ‖q‖ ^ (2 * i + 1) = ‖q‖ ^ (2 * j + 1) := by
    simpa only [x_pow, norm_pow] using congrArg norm hij
  have h := (pow_right_injective₀ (norm_pos_iff.mpr hq0) (ne_of_lt hq)) he
  omega

private lemma one_sub_of_norm {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have he : z = 1 := by linear_combination -h
  rw [he, norm_one] at hz
  exact (lt_irrefl 1) hz

private lemma one_add_x_ne {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) :
    1 + x q j ≠ 0 := by
  have h := one_sub_of_norm (z := -(x q j)) (by simpa only [norm_neg] using x_disk hq j)
  simpa only [sub_neg_eq_add] using h

private lemma firstDen {q a : ℂ} (h : Domain q a) (j : ℕ) :
    1 - a * x q j ≠ 0 := by
  intro hz
  have hx := x_ne h.2.1 j
  apply h.2.2.2 (-((j : ℤ) + 1))
  rw [show 2 * (-((j : ℤ) + 1)) + 1 = -((2 * j + 1 : ℕ) : ℤ) by
    push_cast; ring, zpow_neg, zpow_natCast, ← x_pow]
  apply mul_right_cancel₀ hx
  rw [inv_mul_cancel₀ hx]
  linear_combination -hz

private lemma secondDen {q a : ℂ} (h : Domain q a) (j : ℕ) :
    a - x q j ≠ 0 := by
  apply sub_ne_zero.mpr
  have H := h.2.2.2 (j : ℤ)
  rw [show 2 * (j : ℤ) + 1 = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast] at H
  simpa only [x_pow] using H

private lemma d_ne {q a : ℂ} (h : Domain q a) (j : ℕ) :
    d a (x q j) ≠ 0 := by
  unfold d
  apply mul_ne_zero (firstDen h j)
  rw [show 1 - x q j / a = (a - x q j) / a by
    field_simp [h.2.2.1] <;> ring]
  exact div_ne_zero (secondDen h j) h.2.2.1

private lemma d_node (a z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0) :
    d a z = z * (node z - node a) := by
  unfold d node
  field_simp [ha, hz] <;> ring

private lemma d_at_node_ne {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {i j : ℕ} (hij : i ≠ j) : d (x q j) (x q i) ≠ 0 := by
  have hp : ‖x q j * x q i‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (x_disk hq i).le).trans_lt
      (x_disk hq j)
  unfold d
  refine mul_ne_zero (one_sub_of_norm hp) ?_
  intro hh
  have he : x q i / x q j = 1 := by linear_combination -hh
  have hxx : x q i = x q j := by
    simpa only [one_mul] using (div_eq_iff (x_ne hq0 j)).mp he
  exact hij (x_injective hq hq0 hxx)

private lemma nodes_injective {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Function.Injective (fun j : ℕ => node (x q j)) := by
  intro i j he
  change node (x q i) = node (x q j) at he
  by_contra hn
  have H := d_at_node_ne hq hq0 hn
  rw [d_node _ _ (x_ne hq0 j) (x_ne hq0 i), he, sub_self, mul_zero] at H
  exact H rfl

private lemma pair_fraction {q a : ℂ} (h : Domain q a) (j : ℕ) :
    pairTerm q a j = (1 + 1 / a) * (1 - x q j) / d a (x q j) := by
  have ha := h.2.2.1
  have h1 := firstDen h j
  have h2 := secondDen h j
  have h3 : 1 - x q j / a ≠ 0 := by
    rw [show 1 - x q j / a = (a - x q j) / a by field_simp [ha] <;> ring]
    exact div_ne_zero h2 ha
  unfold pairTerm d
  field_simp [ha, h1, h2, h3] <;> ring

private lemma prod_erase_range {M : Type*} [CommMonoid M]
    (f : ℕ → M) (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, f i) =
      (∏ i ∈ Finset.range j, f i) *
        ∏ i ∈ Finset.range (n - j), f (j + 1 + i) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ n ih =>
    by_cases he : j = n + 1
    · subst j
      simp [Finset.range_add_one]
    · have hj' : j ≤ n := by omega
      have he' : (Finset.range (n + 1 + 1)).erase j =
          insert (n + 1) ((Finset.range (n + 1)).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      rw [he', Finset.prod_insert (by simp), ih j hj',
        show n + 1 - j = n - j + 1 by omega, Finset.prod_range_succ,
        show j + 1 + (n - j) = n + 1 by omega]
      ac_rfl

private lemma poch_range_1239 (a b : ℂ) (n : ℕ) :
    poch a b n = ∏ i ∈ Finset.range n, (1 - a * b ^ i) :=
  finiteQPoch_eq_prod_range a b n

private lemma prefix_step_algebra_1239 (v p e z : ℂ)
    (hp : p ≠ 0) (hz : z ≠ 0) :
    v * p⁻¹ * e * (1 - z⁻¹) =
      (v * (-1)) * (p * z)⁻¹ * (e * (1 - z)) := by
  rw [mul_inv_rev]
  field_simp [hp, hz] <;> ring

private lemma neg_prefix (q : ℂ) (hq0 : q ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (1 - ((Q q) ^ (i + 1))⁻¹)) =
      (-1 : ℂ) ^ j * (q ^ (j * (j + 1)))⁻¹ * E q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hE : E q (j + 1) = E q j * (1 - (Q q) ^ (j + 1)) := by
      have hs : E q (j + 1) = E q j * (1 - Q q * (Q q) ^ j) :=
        Upstream.finiteQPoch_succ (Q q) (Q q) j
      rw [← pow_succ' (Q q) j] at hs
      exact hs
    have hP : q ^ ((j + 1) * (j + 1 + 1)) =
        q ^ (j * (j + 1)) * (Q q) ^ (j + 1) := by
      rw [show (j + 1) * (j + 1 + 1) =
        j * (j + 1) + 2 * (j + 1) by ring, pow_add, pow_mul q 2 (j + 1)]
    rw [Finset.prod_range_succ, ih, hE, hP, pow_succ (-1 : ℂ) j]
    exact prefix_step_algebra_1239 ((-1 : ℂ) ^ j) (q ^ (j * (j + 1)))
      (E q j) ((Q q) ^ (j + 1)) (pow_ne_zero _ hq0)
      (pow_ne_zero _ (pow_ne_zero 2 hq0))

private lemma ratio_upper (q : ℂ) (hq0 : q ≠ 0) (j i : ℕ) :
    x q (j + 1 + i) / x q j = (Q q) ^ (i + 1) := by
  apply (div_eq_iff (x_ne hq0 j)).mpr
  unfold x
  rw [show j + 1 + i = j + (i + 1) by omega, pow_add]
  ring

private lemma ratio_lower (q : ℂ) (hq0 : q ≠ 0) (j i : ℕ) (hi : i < j) :
    x q (j - 1 - i) / x q j = ((Q q) ^ (i + 1))⁻¹ := by
  have H : x q (j - 1 - i) * (Q q) ^ (i + 1) = x q j := by
    unfold x
    rw [mul_assoc, ← pow_add, show j - 1 - i + (i + 1) = j by omega]
  apply (div_eq_iff (x_ne hq0 j)).mpr
  apply (mul_right_cancel₀ (pow_ne_zero (i + 1) (pow_ne_zero 2 hq0)))
  rw [H]
  field_simp [pow_ne_zero (i + 1) (pow_ne_zero 2 hq0)] <;> ring

private lemma erase_ratio_prod (q : ℂ) (hq0 : q ≠ 0) (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, (1 - x q i / x q j)) =
      (-1 : ℂ) ^ j * (q ^ (j * (j + 1)))⁻¹ * E q j * E q (n - j) := by
  rw [prod_erase_range _ n j hj]
  have hl : (∏ i ∈ Finset.range j, (1 - x q i / x q j)) =
      (-1 : ℂ) ^ j * (q ^ (j * (j + 1)))⁻¹ * E q j := by
    calc
      _ = ∏ i ∈ Finset.range j, (1 - x q (j - 1 - i) / x q j) :=
        (Finset.prod_range_reflect (fun i => 1 - x q i / x q j) j).symm
      _ = ∏ i ∈ Finset.range j, (1 - ((Q q) ^ (i + 1))⁻¹) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ratio_lower q hq0 j i (Finset.mem_range.mp hi)]
      _ = _ := neg_prefix q hq0 j
  have hu : (∏ i ∈ Finset.range (n - j), (1 - x q (j + 1 + i) / x q j)) =
      E q (n - j) := by
    change (∏ i ∈ Finset.range (n - j), (1 - x q (j + 1 + i) / x q j)) =
      poch (Q q) (Q q) (n - j)
    rw [poch_range_1239 (Q q) (Q q) (n - j)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ratio_upper q hq0 j i, pow_succ' (Q q) i]
  rw [hl, hu]

/-- The regularized nodal denominator with the omitted diagonal restored. -/
private lemma erase_node_prod (q : ℂ) (hq0 : q ≠ 0) (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, d (x q j) (x q i)) *
        (1 - x q j * x q j) =
      (-1 : ℂ) ^ j * (q ^ (j * (j + 1)))⁻¹ * E q (n - j) * E q (n + j + 1) := by
  have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hall : (∏ i ∈ Finset.range (n + 1), (1 - x q j * x q i)) =
      poch ((Q q) ^ (j + 1)) (Q q) (n + 1) := by
    rw [poch_range_1239 ((Q q) ^ (j + 1)) (Q q) (n + 1)]
    apply Finset.prod_congr rfl
    intro i hi
    unfold x
    rw [pow_succ (Q q) j] <;> ring
  have hsplit : E q (n + j + 1) =
      E q j * poch ((Q q) ^ (j + 1)) (Q q) (n + 1) := by
    simpa only [show j + (n + 1) = n + j + 1 by omega, ← pow_succ' (Q q) j] using
      finiteQPoch_add (Q q) (Q q) j (n + 1)
  unfold d
  rw [Finset.prod_mul_distrib]
  calc
    _ = (∏ i ∈ (Finset.range (n + 1)).erase j, (1 - x q i / x q j)) *
        ((∏ i ∈ (Finset.range (n + 1)).erase j, (1 - x q j * x q i)) *
          (1 - x q j * x q j)) := by ring
    _ = _ := by
      rw [Finset.prod_erase_mul _ _ hmem, hall, erase_ratio_prod q hq0 n j hj, hsplit]
      ring

private lemma coeff_regularizer (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, d (x q j) (x q i)) *
      coeff q n j * (1 - x q j) = 1 := by
  let R := ∏ i ∈ (Finset.range (n + 1)).erase j, d (x q j) (x q i)
  change R * coeff q n j * (1 - x q j) = 1
  have hE1 := finiteEulerPochhammer_ne_zero (Q q) (Q_disk hq) (n - j)
  have hE2 := finiteEulerPochhammer_ne_zero (Q q) (Q_disk hq) (n + j + 1)
  have hP : q ^ (j * (j + 1)) ≠ 0 := pow_ne_zero _ hq0
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  apply mul_right_cancel₀ (one_add_x_ne hq j)
  calc
    (R * coeff q n j * (1 - x q j)) * (1 + x q j) =
        (R * (1 - x q j * x q j)) * coeff q n j := by ring
    _ = 1 + x q j := by
      dsimp [R]
      rw [erase_node_prod q hq0 n j hj]
      unfold coeff
      calc
        _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (1 + x q j) := by
          field_simp [hE1, hE2, hP] <;> ring
        _ = _ := by rw [hsign, one_mul]
    _ = 1 * (1 + x q j) := by ring

private lemma finite_den_prod (q a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    poch (a * q) (Q q) (n + 1) * poch (q / a) (Q q) (n + 1) =
      ∏ i ∈ Finset.range (n + 1), d a (x q i) := by
  rw [poch_range_1239 (a * q) (Q q) (n + 1),
    poch_range_1239 (q / a) (Q q) (n + 1), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  unfold d x
  ring

/-- Lagrange interpolation of the constant polynomial at the distinct
nodes x_j + 1/x_j gives the finite paired partial fraction expansion.
No division by the outside factor 1+1/a is made. -/
private lemma finite_pf {q a : ℂ} (h : Domain q a) (n : ℕ) :
    (1 + 1 / a) /
      (poch (a * q) (Q q) (n + 1) * poch (q / a) (Q q) (n + 1)) =
        ∑ j ∈ Finset.range (n + 1), coeff q n j * pairTerm q a j := by
  classical
  let s := Finset.range (n + 1)
  let r : ℕ → ℂ := fun j => node (x q j)
  have hi : Set.InjOn r (s : Set ℕ) := (nodes_injective h.1 h.2.1).injOn
  have hne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have H := congrArg (Polynomial.eval (node a)) (Lagrange.sum_basis hi hne)
  rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at H
  have hprod : (∏ i ∈ s, d a (x q i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => d_ne h i
  rw [finite_den_prod q a h.2.2.1]
  change (1 + 1 / a) / (∏ i ∈ s, d a (x q i)) = _
  calc
    _ = ((1 + 1 / a) / (∏ i ∈ s, d a (x q i))) *
        (∑ j ∈ s, (Lagrange.basis s r j).eval (node a)) := by rw [H, mul_one]
    _ = ∑ j ∈ s, ((1 + 1 / a) / (∏ i ∈ s, d a (x q i))) *
        (Lagrange.basis s r j).eval (node a) := by rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      let R := ∏ i ∈ s.erase j, d (x q j) (x q i)
      let T := ∏ i ∈ s.erase j, d a (x q i)
      have hR : R ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi'
        exact d_at_node_ne h.1 h.2.1 (Finset.mem_erase.mp hi').1
      have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => d_ne h i
      have hD := d_ne h j
      have hbasis : (Lagrange.basis s r j).eval (node a) = T / R := by
        simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        dsimp [T, R]
        rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi'
        have hn := (Finset.mem_erase.mp hi').1
        have hr : r j - r i ≠ 0 :=
          sub_ne_zero.mpr (fun he => hn ((nodes_injective h.1 h.2.1 he).symm))
        rw [d_node a _ h.2.2.1 (x_ne h.2.1 i),
          d_node (x q j) _ (x_ne h.2.1 j) (x_ne h.2.1 i)]
        change (r j - r i)⁻¹ * (node a - r i) =
          (x q i * (r i - node a)) * (x q i * (r i - r j))⁻¹
        have hr' : r i - r j ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hr))
        field_simp [hr, hr', x_ne h.2.1 i] <;> ring
      have hDT : d a (x q j) * T = ∏ i ∈ s, d a (x q i) := by
        change d a (x q j) * (∏ i ∈ s.erase j, d a (x q i)) =
          ∏ i ∈ s, d a (x q i)
        exact Finset.mul_prod_erase s (fun i : ℕ => d a (x q i)) hj
      have hc : R * coeff q n j * (1 - x q j) = 1 :=
        coeff_regularizer q h.1 h.2.1 n j hjn
      have hc' : coeff q n j * (1 - x q j) = R⁻¹ := by
        apply mul_left_cancel₀ hR
        rw [mul_inv_cancel₀ hR]
        linear_combination hc
      rw [hbasis, ← hDT, pair_fraction h j]
      calc
        _ = (1 + 1 / a) / (d a (x q j) * R) := by
          field_simp [hD, hR, hT] <;> ring
        _ = _ := by
          rw [show coeff q n j * ((1 + 1 / a) * (1 - x q j) / d a (x q j)) =
            (1 + 1 / a) * (coeff q n j * (1 - x q j)) / d a (x q j) by ring,
            hc']
          field_simp [hD, hR] <;> ring

/-! ## The absolutely convergent triangular double series -/

private def kernel (q a : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.2 ≤ p.1 then weight q p.1 * coeff q p.1 p.2 * pairTerm q a p.2 else 0

private lemma pair_bound {q a : ℂ} (h : Domain q a) :
    ∃ C : ℝ, ∀ j : ℕ, ‖pairTerm q a j‖ ≤ C := by
  have hx : Tendsto (x q) atTop (𝓝 0) := by
    first | exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q
          | (have hsimpa_aux := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q; simp only [x, mul_zero] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q; simp only [x, mul_zero] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta x; simpa only [x, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q)
          | (delta mul_zero; simpa only [x, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q)
          | simpa only [x, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Q_disk h.1)).const_mul q
  have h1 : Tendsto (fun j => 1 - a * x q j) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hx.const_mul a)
  have h2 : Tendsto (fun j => a - x q j) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx
  have ht : Tendsto (pairTerm q a) atTop (𝓝 (1 + 1 / a)) := by
    have h3 := ((tendsto_const_nhds (x := (1 : ℂ))).div h1 (one_ne_zero : (1 : ℂ) ≠ 0)).add
      ((tendsto_const_nhds (x := (1 : ℂ))).div h2 h.2.2.1)
    rw [div_one] at h3
    exact h3
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C, fun j => hC _ ⟨j, rfl⟩⟩

private lemma kernel_summable {q a : ℂ} (h : Domain q a) :
    Summable (kernel q a) := by
  obtain ⟨C1, h1⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
    (-q) (Q q) (Q_disk h.1)
  obtain ⟨C2, h2⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
    (-(Q q)) (Q q) (Q_disk h.1)
  obtain ⟨D, hD⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (Q q) (Q q) (Q_disk h.1) (eulerPochhammerInfinity_ne_zero _ (Q_disk h.1))
  obtain ⟨P, hP⟩ := pair_bound h
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0)
  have hC2 : 0 ≤ C2 := (norm_nonneg _).trans (h2 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hg := summable_geometric_of_lt_one (norm_nonneg q) h.1
  have hm : Summable (fun p : ℕ × ℕ =>
      (C1 * C2 * (D * D) * 2 * P) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)) :=
    (hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  apply hm.of_norm_bounded
  rintro ⟨n, j⟩
  by_cases hj : j ≤ n
  · simp only [kernel, if_pos hj]
    have hx : ‖1 + x q j‖ ≤ 2 := calc
      _ ≤ ‖(1 : ℂ)‖ + ‖x q j‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [x_disk h.1 j]
    have hn : ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) h.1.le (by omega)
    have hj' : ‖q‖ ^ (j * (j + 1)) ≤ ‖q‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg _) h.1.le (by nlinarith [Nat.zero_le j])
    simp only [weight, coeff, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    calc
      _ ≤ C1 * C2 * ‖q‖ ^ n *
          (‖q‖ ^ j * 2 * (D * D)) * P := by
        gcongr <;> first
          | exact h1 n
          | exact h2 n
          | exact hn
          | exact hj'
          | exact hx
          | exact hD (n + j + 1)
          | exact hD (n - j)
          | exact hP j
          | assumption
          | positivity
      _ = _ := by ring
  · simp only [kernel, if_neg hj, norm_zero]
    positivity

private lemma row_eval {q a : ℂ} (h : Domain q a) (n : ℕ) :
    (∑' j : ℕ, kernel q a (n,j)) =
      (1 + 1 / a) * (poch (-q) q (2 * n) * q ^ (n + 1) /
        (poch (a * q) (Q q) (n + 1) * poch (q / a) (Q q) (n + 1))) := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (by
    intro j hj
    have hj' : ¬ j ≤ n := by simpa [Finset.mem_range] using hj
    simp [kernel, hj'])]
  have hs : (∑ j ∈ Finset.range (n + 1), kernel q a (n,j)) =
      weight q n * ∑ j ∈ Finset.range (n + 1), coeff q n j * pairTerm q a j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [kernel, if_pos hj']
    ring
  rw [hs, ← finite_pf h n]
  have hp : poch (-q) q (2 * n) = poch (-q) (Q q) n * poch (-(Q q)) (Q q) n := by
    simpa only [show (-q) * q = -(Q q) by ring] using finiteQPoch_even_odd (-q) q n
  rw [hp, weight]
  ring

/-! ## The q-Gauss column -/

private def U (q : ℂ) (j : ℕ) : ℂ := -x q j
private def V (q : ℂ) (j : ℕ) : ℂ := -(Q q) ^ (j + 1)
private def W (q : ℂ) (j : ℕ) : ℂ := (Q q) ^ (2 * j + 2)

private def inner (q : ℂ) (j s : ℕ) : ℂ :=
  poch (U q j) (Q q) s * poch (V q j) (Q q) s /
    (poch (W q j) (Q q) s * E q s) * q ^ s

private def outer (q a : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * (1 + x q j) *
    poch (-q) (Q q) j * poch (-(Q q)) (Q q) j /
      E q (2 * j + 1) * pairTerm q a j

private lemma V_eq (q : ℂ) (j : ℕ) : V q j = q * U q j := by
  unfold V U x
  rw [pow_succ]
  ring

private lemma W_eq (q : ℂ) (j : ℕ) : W q j = V q j ^ 2 := by
  unfold W V
  rw [show 2 * j + 2 = (j + 1) * 2 by ring, pow_mul]
  ring

private lemma W_disk {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : ‖W q j‖ < 1 := by
  unfold W
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Q_disk hq) (by omega)

private lemma U_shift_1239 (q : ℂ) (j : ℕ) :
    (-q) * (Q q) ^ j = U q j := by
  unfold U x
  ring

private lemma V_shift_1239 (q : ℂ) (j : ℕ) :
    -(Q q) * (Q q) ^ j = V q j := by
  unfold V
  rw [pow_succ' (Q q) j] <;> ring

private lemma W_shift_1239 (q : ℂ) (j : ℕ) :
    Q q * (Q q) ^ (2 * j + 1) = W q j := by
  unfold W
  calc
    _ = (Q q) ^ ((2 * j + 1) + 1) := (pow_succ' (Q q) (2 * j + 1)).symm
    _ = _ := by congr 1 <;> omega

private lemma column_shift_algebra_1239
    (A B C D Es Ej Ws p r u v z w f : ℂ) (hp : p * r = u * v) :
    ((A * B) * (C * D) * p) * (z * r * w / (Es * (Ej * Ws))) * f =
      (z * u * w * A * C / Ej * f) * (B * D / (Ws * Es) * v) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (p * r) * (A * B * C * D * Es⁻¹ * Ej⁻¹ * Ws⁻¹ * z * w * f) := by ring
    _ = _ := by rw [hp]; ring

set_option maxHeartbeats 2000000 in
private lemma kernel_shift {q a : ℂ} (h : Domain q a) (j s : ℕ) :
    kernel q a (s + j,j) = outer q a j * inner q j s := by
  have h1 : poch (-q) (Q q) (s + j) =
      poch (-q) (Q q) j * poch (U q j) (Q q) s := by
    calc
      _ = poch (-q) (Q q) (j + s) := by rw [Nat.add_comm s j]
      _ = poch (-q) (Q q) j * poch ((-q) * (Q q) ^ j) (Q q) s :=
        finiteQPoch_add (-q) (Q q) j s
      _ = _ := by rw [U_shift_1239 q j]
  have h2 : poch (-(Q q)) (Q q) (s + j) =
      poch (-(Q q)) (Q q) j * poch (V q j) (Q q) s := by
    calc
      _ = poch (-(Q q)) (Q q) (j + s) := by rw [Nat.add_comm s j]
      _ = poch (-(Q q)) (Q q) j * poch (-(Q q) * (Q q) ^ j) (Q q) s :=
        finiteQPoch_add (-(Q q)) (Q q) j s
      _ = _ := by rw [V_shift_1239 q j]
  have he : E q (s + j + j + 1) =
      E q (2 * j + 1) * poch (W q j) (Q q) s := by
    calc
      _ = E q ((2 * j + 1) + s) := by
        rw [show s + j + j + 1 = (2 * j + 1) + s by omega]
      _ = E q (2 * j + 1) * poch (Q q * (Q q) ^ (2 * j + 1)) (Q q) s :=
        finiteQPoch_add (Q q) (Q q) (2 * j + 1) s
      _ = _ := by rw [W_shift_1239 q j]
  have hp : q ^ (s + j + 1) * q ^ (j * (j + 1)) =
      q ^ ((j + 1) ^ 2) * q ^ s := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  change (if j ≤ s + j then weight q (s + j) * coeff q (s + j) j *
    pairTerm q a j else 0) = outer q a j * inner q j s
  rw [if_pos (show j ≤ s + j by omega)]
  unfold weight coeff outer inner
  rw [h1, h2, he, show s + j - j = s by omega]
  exact column_shift_algebra_1239
    (poch (-q) (Q q) j) (poch (U q j) (Q q) s)
    (poch (-(Q q)) (Q q) j) (poch (V q j) (Q q) s)
    (E q s) (E q (2 * j + 1)) (poch (W q j) (Q q) s)
    (q ^ (s + j + 1)) (q ^ (j * (j + 1))) (q ^ ((j + 1) ^ 2))
    (q ^ s) ((-1 : ℂ) ^ j) (1 + x q j) (pairTerm q a j) hp

private lemma gauss_column (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    (∑' s : ℕ, inner q j s) =
      pinf (U q j * Q q) (Q q) * pinf (V q j) (Q q) /
        (pinf (W q j) (Q q) * pinf q (Q q)) := by
  have hu : U q j ≠ 0 := neg_ne_zero.mpr (x_ne hq0 j)
  have hv : V q j ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero 2 hq0))
  have hw : ‖W q j‖ < 1 := W_disk hq j
  have hb : W q j * (1 / U q j) = U q j * Q q := by
    rw [W_eq, V_eq]
    field_simp [hu] <;> ring
  have hc : W q j * (1 / V q j) = V q j := by
    rw [W_eq]
    field_simp [hv] <;> ring
  have hz : W q j * (1 / U q j) * (1 / V q j) = q := by
    rw [hb, V_eq]
    field_simp [hu, hq0] <;> ring
  have hdom : RNotes.PartII.Chapter01.QGauss.sourceDomain
      (W q j) (1 / U q j) (1 / V q j) (Q q) :=
    ⟨Q_disk hq, by rw [hz]; exact hq,
      mul_ne_zero (one_div_ne_zero hu) (one_div_ne_zero hv)⟩
  have H := RNotes.PartII.Chapter01.QGauss.crossMultiplied
    (W q j) (1 / U q j) (1 / V q j) (Q q) hdom
    (finiteQPoch_ne_zero_of_norm_lt_one _ _ hw (Q_disk hq))
  rw [RNotes.PartII.Chapter01.QGauss.crossMultipliedStatement, hz, hb, hc] at H
  have hs : RNotes.PartII.Chapter01.QGauss.series
      (W q j) (1 / U q j) (1 / V q j) (Q q) = ∑' s : ℕ, inner q j s := by
    unfold RNotes.PartII.Chapter01.QGauss.series
    apply tsum_congr
    intro s
    unfold RNotes.PartII.Chapter01.QGauss.term inner
    rw [hz]
    simp only [one_div, inv_inv]
  rw [hs] at H
  have hW : pinf (W q j) (Q q) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hw (Q_disk hq)
  have hqI : pinf q (Q q) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (Q q) hq (Q_disk hq)
  change pinf (V q j) (Q q) * pinf (U q j * Q q) (Q q) =
    pinf (W q j) (Q q) * pinf q (Q q) * (∑' s : ℕ, inner q j s) at H
  apply (eq_div_iff (mul_ne_zero hW hqI)).mpr
  calc
    _ = (pinf (W q j) (Q q) * pinf q (Q q)) * (∑' s : ℕ, inner q j s) :=
      mul_comm _ _
    _ = pinf (V q j) (Q q) * pinf (U q j * Q q) (Q q) := H.symm
    _ = _ := mul_comm _ _

private lemma product_column_algebra_1239 (P Z A B C D F G I J : ℂ) :
    (P * Z * A * B / C * J) * (D * F / (G * I)) =
      ((A * (Z * D)) * (B * F) / (I * (C * G))) * (P * J) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 2000000 in
private lemma product_column (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    outer q a j *
      (pinf (U q j * Q q) (Q q) * pinf (V q j) (Q q) /
        (pinf (W q j) (Q q) * pinf q (Q q))) =
      (pinf (-q) q / pinf q q) *
        ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * pairTerm q a j) := by
  have hA : pinf (-q) (Q q) =
      poch (-q) (Q q) j * ((1 + x q j) * pinf (U q j * Q q) (Q q)) := by
    have hstep : pinf (U q j) (Q q) =
        (1 - U q j) * pinf (U q j * Q q) (Q q) :=
      qPochhammerInfinity_one_step (U q j) (Q q) (Q_disk hq)
    have hfac : 1 - U q j = 1 + x q j := by simp only [U, sub_neg_eq_add]
    calc
      _ = poch (-q) (Q q) j * pinf ((-q) * (Q q) ^ j) (Q q) :=
        qPochhammerInfinity_eq_finite_mul_shift (-q) (Q q) (Q_disk hq) j
      _ = _ := by rw [U_shift_1239 q j, hstep, hfac]
  have hB : pinf (-(Q q)) (Q q) =
      poch (-(Q q)) (Q q) j * pinf (V q j) (Q q) := by
    calc
      _ = poch (-(Q q)) (Q q) j * pinf (-(Q q) * (Q q) ^ j) (Q q) :=
        qPochhammerInfinity_eq_finite_mul_shift (-(Q q)) (Q q) (Q_disk hq) j
      _ = _ := by rw [V_shift_1239 q j]
  have hE : pinf (Q q) (Q q) =
      E q (2 * j + 1) * pinf (W q j) (Q q) := by
    calc
      _ = E q (2 * j + 1) * pinf (Q q * (Q q) ^ (2 * j + 1)) (Q q) :=
        qPochhammerInfinity_eq_finite_mul_shift (Q q) (Q q) (Q_disk hq) (2 * j + 1)
      _ = _ := by rw [W_shift_1239 q j]
  have hp : pinf q q = pinf q (Q q) * pinf (Q q) (Q q) := by
    simpa only [show q * q = Q q by ring] using qPochhammerInfinity_even_odd q q hq
  have hn : pinf (-q) q = pinf (-q) (Q q) * pinf (-(Q q)) (Q q) := by
    simpa only [show (-q) * q = -(Q q) by ring] using qPochhammerInfinity_even_odd (-q) q hq
  unfold outer
  rw [hn, hp, hA, hB, hE]
  exact product_column_algebra_1239 ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2))
    (1 + x q j) (poch (-q) (Q q) j) (poch (-(Q q)) (Q q) j)
    (E q (2 * j + 1)) (pinf (U q j * Q q) (Q q)) (pinf (V q j) (Q q))
    (pinf (W q j) (Q q)) (pinf q (Q q)) (pairTerm q a j)

private lemma column_eval {q a : ℂ} (h : Domain q a) (j : ℕ) :
    (∑' s : ℕ, kernel q a (s + j,j)) =
      (pinf (-q) q / pinf q q) *
        ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * pairTerm q a j) := by
  calc
    _ = ∑' s : ℕ, outer q a j * inner q j s := tsum_congr (kernel_shift h j)
    _ = _ := by
      rw [tsum_mul_left, gauss_column q h.1 h.2.1, product_column q a h.1 h.2.1]

private lemma ramPhi_ratio (q : ℂ) (hq : ‖q‖ < 1) :
    1 / ramPhi (-q) = pinf (-q) q / pinf q q := by
  have hphi : ramPhi (-q) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    unfold ramPhi RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg ramanujanTheta
    apply tsum_congr
    intro k
    unfold ramanujanThetaTerm
    rw [← pow_add]
    congr 1
    apply Int.ofNat_inj.mp
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, sq_abs]
    have h1 : 2 * thetaForwardInteger k = k * (k + 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_succ_self k).two_dvd
    have h2 : 2 * thetaBackwardInteger k = k * (k - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
    nlinarith
  rw [hphi, RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]
  simp [one_div, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2000000 in
/-- Entry 12.3.9, (12.3.20). -/
theorem entry_12_3_9 (q a : ℂ) (h : Domain q a) :
    (1 + 1 / a) * (∑' n : ℕ, poch (-q) q (2 * n) * q ^ (n + 1) /
        (poch (a * q) (q ^ 2) (n + 1) * poch (q / a) (q ^ 2) (n + 1))) =
      1 / ramPhi (-q) * ∑' n : ℕ, (-1 : ℂ) ^ n *
        (q ^ ((n + 1) ^ 2) / (1 - a * q ^ (2 * n + 1)) +
          q ^ ((n + 1) ^ 2) / (a - q ^ (2 * n + 1))) := by
  have hs := kernel_summable h
  have hrow :
      (∑' p : ℕ × ℕ, kernel q a p) =
        (1 + 1 / a) * (∑' n : ℕ, poch (-q) q (2 * n) * q ^ (n + 1) /
          (poch (a * q) (q ^ 2) (n + 1) * poch (q / a) (q ^ 2) (n + 1))) := by
    rw [hs.tsum_prod, ← tsum_mul_left]
    exact tsum_congr (row_eval h)
  have hsplit := RNotes.PartII.Chapter03.RamanujanOnePsiOne.tsum_split_by_difference
    (kernel q a) hs
  have hupper : (∑' m : ℕ, ∑' k : ℕ, kernel q a (k, k + m + 1)) = 0 := by
    have hzero (m k : ℕ) : kernel q a (k, k + m + 1) = 0 := by
      unfold kernel
      exact if_neg (show ¬ k + m + 1 ≤ k by omega)
    simp only [hzero, tsum_zero]
  rw [hupper, add_zero] at hsplit
  have hs' : Summable (fun p : ℕ × ℕ => kernel q a (p.1 + p.2,p.2)) := by
    simpa [Function.comp_def,
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.lowerTriangleEquiv] using
      (RNotes.PartII.Chapter03.RamanujanOnePsiOne.lowerTriangleEquiv.symm.summable_iff.mpr
        (hs.subtype RNotes.PartII.Chapter03.RamanujanOnePsiOne.lowerTriangle))
  have hswap : (∑' s : ℕ, ∑' j : ℕ, kernel q a (s + j,j)) =
      ∑' j : ℕ, ∑' s : ℕ, kernel q a (s + j,j) :=
    hs'.tsum_comm.symm
  rw [hswap] at hsplit
  calc
    _ = ∑' p : ℕ × ℕ, kernel q a p := hrow.symm
    _ = ∑' j : ℕ, ∑' s : ℕ, kernel q a (s + j,j) := hsplit
    _ = ∑' j : ℕ, (pinf (-q) q / pinf q q) *
        ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * pairTerm q a j) :=
      tsum_congr (column_eval h)
    _ = _ := by
      rw [tsum_mul_left, ← ramPhi_ratio q h.1]
      apply congrArg (fun z : ℂ => (1 / ramPhi (-q)) * z)
      apply tsum_congr
      intro j
      rw [pairTerm, x_pow]
      ring

end

end RNotes.PartI.Chapter12.Entry_12_3_9


