-- Prove2me | Definitions.hex_4c.hex_2b.Def_RNotes_P2M_PartI_entry_1_4_1_sqrt_aux
-- name    : RNotes_P2M_PartI_entry_1_4_1_sqrt_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:47:00.650173+00:00
-- url     : https://prove2.me/theorems/4c2b372a-ca9f-5f63-a731-cd185d897100
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_sqrt_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_sqrt_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_sqrt_aux of the rnote repository at 91815bf1.

import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter
open scoped Topology

/-!
# Square-root q-product machinery for Entry 1.4.1

The coherent roots `ch1SqrtPoch` are factorwise principal square roots.  This
file records that they square to the corresponding q-products, that the factors
are multipliable, and that the full root splits into its five residue classes.
-/
namespace RamanujanLostNotebook.PartI

/-- The coherent square root is the principal complex square root. -/
lemma ch1SquareRoot_sq (z : ℂ) : ch1SquareRoot z ^ 2 = z := by
  unfold ch1SquareRoot
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

/-- Real part of the principal square root. -/
lemma ch1SquareRoot_re (z : ℂ) :
    (ch1SquareRoot z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
  unfold ch1SquareRoot
  rw [one_div]
  exact Complex.cpow_inv_two_re z

/-- A factor in the right half-plane: the principal root is within one of the
factor's deviation from one. -/
lemma ch1SquareRoot_sub_one_le (z : ℂ) (hz : 0 < z.re) :
    ‖ch1SquareRoot z - 1‖ ≤ ‖z - 1‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hre : 0 < (ch1SquareRoot z).re := by
    rw [ch1SquareRoot_re]
    apply Real.sqrt_pos.mpr
    have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
    linarith
  have hne : ch1SquareRoot z + 1 ≠ 0 := by
    intro h
    have h0 : (ch1SquareRoot z).re + 1 = 0 := by
      simpa using congrArg Complex.re h
    have hre' : (ch1SquareRoot z).re = -1 := by linarith
    linarith
  have hfac : ch1SquareRoot z - 1 = (z - 1) / (ch1SquareRoot z + 1) := by
    rw [eq_div_iff hne]
    linear_combination ch1SquareRoot_sq z
  rw [hfac, norm_div]
  have hnorm : (1:ℝ) ≤ ‖ch1SquareRoot z + 1‖ := by
    calc (1:ℝ) ≤ (ch1SquareRoot z).re + 1 := by linarith
      _ ≤ ‖ch1SquareRoot z + 1‖ := by
        have h := Complex.re_le_norm (ch1SquareRoot z + 1)
        simpa only [Complex.add_re, Complex.one_re] using h
  rw [div_le_iff₀ (by positivity)]
  calc ‖z - 1‖ = ‖z - 1‖ * 1 := by ring
    _ ≤ ‖z - 1‖ * ‖ch1SquareRoot z + 1‖ :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

/-- Every factor has positive real part when both parameters are in the disk. -/
lemma one_sub_mul_pow_re_pos (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    0 < (1 - a * q^n).re := by
  have hqn : ‖q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖a * q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖^n ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hqn (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  have h2 : (a * q^n).re ≤ ‖a * q^n‖ := Complex.re_le_norm _
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- Multipliability of the factorwise roots, on the disk. -/
lemma ch1SqrtPoch_multipliable (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ n : ℕ, 0 < (1 - a * q^n).re) :
    Multipliable (fun n : ℕ => ch1SquareRoot (1 - a * q^n)) := by
  let f : ℕ → ℂ := fun n => ch1SquareRoot (1 - a * q^n)
  have hbase : Summable (fun n : ℕ => ‖a‖ * ‖q‖^n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  have hbound' : ∀ n : ℕ, ‖f n - 1‖ ≤ ‖a‖ * ‖q‖^n := by
    intro n
    calc ‖f n - 1‖ ≤ ‖(1 - a * q^n) - 1‖ := ch1SquareRoot_sub_one_le _ (ha n)
      _ = ‖a‖ * ‖q‖^n := by
        rw [show 1 - a * q^n - 1 = -(a * q^n) by ring, norm_neg, norm_mul, norm_pow]
  have hbound : ∀ n : ℕ, ‖‖f n - 1‖‖ ≤ ‖a‖ * ‖q‖^n := by
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound' n
  have hs : Summable (fun n : ℕ => ‖f n - 1‖) :=
    hbase.of_norm_bounded hbound
  have hm := multipliable_one_add_of_summable hs
  refine hm.congr ?_
  intro n
  simp only [f]
  ring

/-- Splitting the factorwise root into its five residue classes. -/
lemma ch1SqrtPoch_p_dissection (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ch1SqrtPoch a q = ∏ j : Fin 5, ch1SqrtPoch (a * q^j.val) (q^5) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let e : ℕ ≃ Fin 5 × ℕ := (Nat.divModEquiv 5).trans (Equiv.prodComm _ _)
  have hterm (j : Fin 5) (n : ℕ) :
      ch1SquareRoot (1 - a * q^(e.symm (j,n))) =
        ch1SquareRoot (1 - (a*q^j.val) * (q^5)^n) := by
    have he : e.symm (j,n) = n*5 + j.val := by
      simp [e, Nat.divModEquiv]
    rw [he]
    congr 1
    rw [pow_add, pow_mul]
    ring
  have hfull : Multipliable (fun x : Fin 5 × ℕ => ch1SquareRoot (1 - a * q^(e.symm x))) :=
    (e.symm.multipliable_iff
      (f := fun n : ℕ => ch1SquareRoot (1 - a * q^n))).mpr
      (ch1SqrtPoch_multipliable a q hq (fun n => one_sub_mul_pow_re_pos a q ha hq n))
  have hfiber (j : Fin 5) :
      Multipliable (fun n : ℕ => ch1SquareRoot (1 - a * q^(e.symm (j,n)))) := by
    simp_rw [hterm]
    apply ch1SqrtPoch_multipliable
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    · intro n
      apply one_sub_mul_pow_re_pos
      · rw [norm_mul, norm_pow]
        have h1 : ‖q‖^j.val ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        calc ‖a‖ * ‖q‖^j.val ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
          _ = ‖a‖ := mul_one _
          _ < 1 := ha
      · rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [ch1SqrtPoch, ← e.symm.tprod_eq (fun n => ch1SquareRoot (1 - a * q^n)),
    hfull.tprod_prod' hfiber, tprod_fintype]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ch1SqrtPoch]
  exact tprod_congr (hterm j)

/-- The coherent square root of a q-product squares to the q-product. -/
lemma ch1SqrtPoch_sq (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ n : ℕ, 0 < (1 - a * q^n).re) :
    (ch1SqrtPoch a q)^2 = RNotes.qPochhammerInfinity a q := by
  let f : ℕ → ℂ := fun n => ch1SquareRoot (1 - a * q^n)
  have hf : Multipliable f := ch1SqrtPoch_multipliable a q hq ha
  have hpow := hf.tprod_pow 2
  rw [ch1SqrtPoch]
  change (∏' n : ℕ, f n)^2 = _
  rw [← hpow]
  apply tprod_congr
  intro n
  simp only [f]
  exact ch1SquareRoot_sq _

end RamanujanLostNotebook.PartI


