-- Prove2me | Definitions.hex_47.hex_74.Def_NCTBatch025
-- name    : NCTBatch025
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:02:13.205066+00:00
-- url     : https://prove2.me/theorems/4774f985-8dd6-5c13-b2fa-a2ccbba7e819
-- title:
--   Polynomial tests and self-dual coordinates over finite fields
-- statement:
--   Evaluation on a line reduces multivariate tests to one variable. A Schwartz–Zippel bound controls accidental agreement of distinct polynomials. The characteristic-two coordinate construction describes the field operations and the anticommutation condition for the Pauli test used in question reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/LineRestrict.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.SchwartzZippel, MIPRE.Foundations.LowDegree.Encoding, MIPRE.Foundations.LowDegree.Anticomm, MIPRE.Foundations.LowDegree.SelfDualize, MIPRE.Foundations.LowDegree.BinaryFiniteFieldDegree.

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.LowDegree.SchwartzZippel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/








section

/-!
# The Schwartz–Zippel lemma, in the form the low-degree machinery uses

Blueprint `lem:schwartz-zippel`: two *unequal* polynomials `f, g : 𝔽_q^m → 𝔽_q` of total
degree at most `d` agree at a uniformly random point with probability at most `d / q`.

Mathlib proves the lemma for a single nonzero polynomial and a product of arbitrary finite
subsets (`MvPolynomial.schwartz_zippel_totalDegree`, `schwartz_zippel_sum_degreeOf`).
Everything here is the specialization the paper and the blueprint actually quote:

* the subsets are all of `F`, so the denominator is `q ^ m` rather than `∏ #(S i)`;
* the event is `f = g` rather than `f - g = 0`;
* the bound is stated over `ℝ`, which is where the low-degree machinery's error terms live.

Three forms, because three different consumers want three different shapes:

* `prob_agree_le_totalDegree` — the blueprint's statement, a probability over `ℝ`;
* `prob_agree_le_individualDegree` — the individual-degree variant the blueprint asks for
  alongside it (`m * d / q`, since a polynomial of individual degree `d` in `m` variables
  has total degree at most `m * d`, and this route avoids that lossy step);
* `card_agree_le_of_natDegree` — the univariate case as a count rather than a probability,
  which is the form `lem:lidt-sync-transfer` uses ("two distinct univariate polynomials of
  degree `d` agree at no more than `d` of the `q` points").

The `ℚ≥0`-valued intermediate is kept private: it is Mathlib's shape, not ours.
-/

noncomputable section

namespace MIPRE.LowDegree

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The points of `𝔽_q^m` at which two polynomials agree. -/
def agree (f g : MvPolynomial (Fin m) F) : Finset (Fin m → F) :=
  {x ∈ univ | eval x f = eval x g}

@[simp] theorem mem_agree {f g : MvPolynomial (Fin m) F} {x : Fin m → F} :
    x ∈ agree f g ↔ eval x f = eval x g := by
  simp [agree]

/-- `agree f g` is the zero set of `f - g`, in the shape Mathlib's lemma states. -/
theorem agree_eq_filter (f g : MvPolynomial (Fin m) F) :
    agree f g = {x ∈ Fintype.piFinset fun _ : Fin m => (univ : Finset F) | eval x (f - g) = 0} := by
  ext x
  simp [agree, sub_eq_zero]

/-- The `ℚ≥0`-valued bound, straight from Mathlib, with the denominators evaluated. -/
theorem nnrat_prob_agree_le {f g : MvPolynomial (Fin m) F} (hfg : f ≠ g) :
    ((agree f g).card : ℚ≥0) / (Fintype.card F : ℚ≥0) ^ m
      ≤ ((f - g).totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree (sub_ne_zero.mpr hfg) (univ : Finset F)
  rw [agree_eq_filter]
  simpa [Finset.card_univ] using h

/-- **Schwartz–Zippel** (blueprint `lem:schwartz-zippel`): two unequal polynomials of total
degree at most `d` in `m` variables over a finite field of size `q` agree at a uniformly
random point of `𝔽_q^m` with probability at most `d / q`. -/
theorem prob_agree_le_totalDegree {f g : MvPolynomial (Fin m) F} (hfg : f ≠ g) {d : ℕ}
    (hf : f.totalDegree ≤ d) (hg : g.totalDegree ≤ d) :
    ((agree f g).card : ℝ) / (Fintype.card F : ℝ) ^ m ≤ (d : ℝ) / Fintype.card F := by
  have h := nnrat_prob_agree_le hfg
  have hd : (f - g).totalDegree ≤ d := (MvPolynomial.totalDegree_sub f g).trans (max_le hf hg)
  have hstep : ((f - g).totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0)
      ≤ (d : ℚ≥0) / (Fintype.card F : ℚ≥0) := by gcongr
  have h' := NNRat.cast_mono (K := ℝ) (h.trans hstep)
  push_cast [NNRat.cast_pow] at h'
  exact h'

/-- The individual-degree variant: if `f ≠ g` and both have degree at most `d` in each of
the `m` variables separately, they agree with probability at most `m * d / q`. -/
theorem prob_agree_le_individualDegree {f g : MvPolynomial (Fin m) F} (hfg : f ≠ g) {d : ℕ}
    (hf : ∀ i, f.degreeOf i ≤ d) (hg : ∀ i, g.degreeOf i ≤ d) :
    ((agree f g).card : ℝ) / (Fintype.card F : ℝ) ^ m ≤ (m : ℝ) * d / Fintype.card F := by
  have h : ((agree f g).card : ℚ≥0) / (Fintype.card F : ℚ≥0) ^ m
      ≤ ∑ i : Fin m, ((f - g).degreeOf i : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
    have h₀ := MvPolynomial.schwartz_zippel_sum_degreeOf (sub_ne_zero.mpr hfg)
      (fun _ : Fin m => (univ : Finset F))
    rw [agree_eq_filter]
    simpa [Finset.card_univ, Finset.prod_const] using h₀
  have hd : ∀ i, (f - g).degreeOf i ≤ d := fun i =>
    (MvPolynomial.degreeOf_sub_le i f g).trans (max_le (hf i) (hg i))
  have hstep : ∑ i : Fin m, ((f - g).degreeOf i : ℚ≥0) / (Fintype.card F : ℚ≥0)
      ≤ (m : ℚ≥0) * d / (Fintype.card F : ℚ≥0) := by
    calc ∑ i : Fin m, ((f - g).degreeOf i : ℚ≥0) / (Fintype.card F : ℚ≥0)
        ≤ ∑ _i : Fin m, (d : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
          Finset.sum_le_sum fun i _ => by gcongr; exact_mod_cast hd i
      _ = (m : ℚ≥0) * d / (Fintype.card F : ℚ≥0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc]
  have h' := NNRat.cast_mono (K := ℝ) (h.trans hstep)
  push_cast [NNRat.cast_pow] at h'
  exact h'

/-- **The majority test used by the classical PCP.** If the field has at least
`2 * m * d` elements, agreement at more than half the points forces polynomial equality.
The strict acceptance threshold is essential when the field-size bound is an equality. -/
theorem eq_of_majority_agree {f g : MvPolynomial (Fin m) F} {d : ℕ}
    (hf : ∀ i, f.degreeOf i ≤ d) (hg : ∀ i, g.degreeOf i ≤ d)
    (hsize : 2 * (m * d) ≤ Fintype.card F)
    (hmajority : Fintype.card F ^ m < 2 * (agree f g).card) : f = g := by
  by_contra hne
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := pow_pos hq _
  have hcount : (Fintype.card F : ℝ) ^ m < 2 * ((agree f g).card : ℝ) := by
    exact_mod_cast hmajority
  have hs : 2 * ((m : ℝ) * d) ≤ Fintype.card F := by exact_mod_cast hsize
  have hlow : (1 / 2 : ℝ) < ((agree f g).card : ℝ) / (Fintype.card F : ℝ) ^ m := by
    apply (lt_div_iff₀ hpow).mpr
    linarith
  have hupp : (m : ℝ) * d / Fintype.card F ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hq).mpr
    linarith
  exact (not_lt_of_ge ((prob_agree_le_individualDegree hne hf hg).trans hupp)) hlow

/-- A verifier may impose other tests as well: agreement on any accepted set larger
than half the field cube already forces the same identity. -/
theorem eq_of_majority_subset {f g : MvPolynomial (Fin m) F} {d : ℕ}
    (hf : ∀ i, f.degreeOf i ≤ d) (hg : ∀ i, g.degreeOf i ≤ d)
    (hsize : 2 * (m * d) ≤ Fintype.card F) (S : Finset (Fin m → F))
    (hS : ∀ x ∈ S, eval x f = eval x g)
    (hmajority : Fintype.card F ^ m < 2 * S.card) : f = g := by
  apply eq_of_majority_agree hf hg hsize
  apply hmajority.trans_le
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro x hx
  exact mem_agree.mpr (hS x hx)

/-- The univariate case, as a count: two unequal polynomials of degree at most `d` over a
field agree at no more than `d` points. This is the form `lem:lidt-sync-transfer` uses. -/
theorem card_agree_le_of_natDegree {p q : Polynomial F} (hpq : p ≠ q) {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    #{t ∈ (univ : Finset F) | p.eval t = q.eval t} ≤ d := by
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hsubset : ({t ∈ (univ : Finset F) | p.eval t = q.eval t} : Finset F).val ⊆ (p - q).roots := by
    intro t ht
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Polynomial.mem_roots hne]
    simpa [Polynomial.IsRoot, sub_eq_zero] using ht
  exact (Polynomial.card_le_degree_of_subset_roots hsubset).trans
    ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq))

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.Encoding -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The low-degree code

The paper's `sec:ld-encoding`: the multilinear indicator polynomials of the Boolean subcube,
the *low-degree encoding* `g_a` of a vector indexed by the subcube, and the decoding map
`Coded_H`. This is the code the PCP of `thm:pcp-decider` commits to, and the `a = Coded(g₁)`
of its soundness conclusion.

* `ind y = ∏_{i : yᵢ = 1} Xᵢ · ∏_{i : yᵢ = 0} (1 - Xᵢ)` — on the subcube, `1` at `y` and `0`
  elsewhere (`eval_ind`);
* `pt y` is the subcube point of `y : Fin m → Bool`, identifying `{0,1}` with `{0, 1} ⊆ F`;
* `ldEnc a = ∑_y a y · ind y` — the multilinear polynomial with `g_a(y) = a y`
  (`eval_ldEnc`), of individual degree at most `1` (`degreeOf_ldEnc_le`);
* `codedOn H g` reads `g` back off the subcube, replacing a value outside `H` by `0`. It is a
  left inverse of `ldEnc` on `H`-valued vectors (`codedOn_ldEnc`), and `coded = codedOn {0,1}`
  is the Boolean decoding map, which always returns a `{0,1}`-valued vector (`coded_eq`).

Nothing here is about the cost model: these are polynomials, and the verifier's arithmetic on
their bit representations is a separate matter (the admissible field of `lem:self-dual-basis`).
-/

noncomputable section

namespace MIPRE.LowDegree

open Finset MvPolynomial

variable {F : Type*} [CommRing F] {m : ℕ}

/-! ## The subcube -/

/-- `{0,1} ⊆ F` on single bits. -/
def ofBool (b : Bool) : F := if b then 1 else 0

/-- The point of `F^m` corresponding to `y ∈ {0,1}^m`, under `{0,1} ⊆ F`. -/
def pt (y : Fin m → Bool) : Fin m → F := fun i => ofBool (y i)

/-! ## The indicator polynomials -/

/-- `ind y`, the multilinear polynomial that is `1` at the subcube point `y` and `0` at every
other subcube point. -/
def ind (y : Fin m → Bool) : MvPolynomial (Fin m) F :=
  ∏ i, if y i then X i else 1 - X i

theorem eval_ind (y z : Fin m → Bool) :
    eval (pt z) (ind y) = if y = z then (1 : F) else 0 := by
  have key : ∀ i : Fin m, eval (pt z) (if y i then X i else 1 - X i)
      = if y i = z i then (1 : F) else 0 := by
    intro i
    cases hy : y i <;> cases hz : z i <;> simp [pt, ofBool, hz]
  rw [ind, map_prod]
  simp only [key]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem degreeOf_ind_le [Nontrivial F] (y : Fin m → Bool) (i : Fin m) :
    (ind y : MvPolynomial (Fin m) F).degreeOf i ≤ 1 := by
  have hfac : ∀ j : Fin m, (if y j then (X j : MvPolynomial (Fin m) F) else 1 - X j).degreeOf i
      ≤ if i = j then 1 else 0 := by
    intro j
    have hX : (X j : MvPolynomial (Fin m) F).degreeOf i ≤ if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, MvPolynomial.degreeOf_X_of_ne h]
    cases hy : y j
    · simp only [Bool.false_eq_true, if_false]
      exact (MvPolynomial.degreeOf_sub_le i 1 (X j)).trans (by simpa using hX)
    · simpa [hy] using hX
  rw [ind]
  refine (MvPolynomial.degreeOf_prod_le i univ
    (fun j => if y j then (X j : MvPolynomial (Fin m) F) else 1 - X j)).trans ?_
  refine (Finset.sum_le_sum fun j _ => hfac j).trans ?_
  simp

/-! ## The encoding -/

/-- The **low-degree encoding** of `a : {0,1}^m → F`: the multilinear polynomial with
`g_a(y) = a y` on the subcube. -/
def ldEnc (a : (Fin m → Bool) → F) : MvPolynomial (Fin m) F :=
  ∑ y : Fin m → Bool, C (a y) * ind y

@[simp] theorem eval_ldEnc (a : (Fin m → Bool) → F) (y : Fin m → Bool) :
    eval (pt y) (ldEnc a) = a y := by
  rw [ldEnc, map_sum]
  simp only [map_mul, eval_C, eval_ind]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz; simp [if_neg (fun h : z = y => hz h)]
  · intro h; exact absurd (mem_univ y) h

theorem degreeOf_ldEnc_le [Nontrivial F] (a : (Fin m → Bool) → F) (i : Fin m) :
    (ldEnc a).degreeOf i ≤ 1 := by
  rw [ldEnc]
  refine (MvPolynomial.degreeOf_sum_le i univ (fun y => C (a y) * ind y)).trans ?_
  refine Finset.sup_le fun y _ => ?_
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by simpa using degreeOf_ind_le (F := F) y i)

theorem totalDegree_ind_le [Nontrivial F] (y : Fin m → Bool) :
    (ind y : MvPolynomial (Fin m) F).totalDegree ≤ m := by
  have hfac : ∀ j : Fin m,
      (if y j then (X j : MvPolynomial (Fin m) F) else 1 - X j).totalDegree ≤ 1 := by
    intro j
    cases hy : y j
    · simp only [Bool.false_eq_true, if_false]
      exact le_trans (MvPolynomial.totalDegree_sub 1 (X j)) (by simp)
    · simp
  rw [ind]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => hfac j) ?_
  simp

/-- **The encoding is multilinear, hence of total degree at most `m`.** This is the bound that
makes the restriction of `g_a` to a line a polynomial of degree at most `m`. -/
theorem totalDegree_ldEnc_le [Nontrivial F] (a : (Fin m → Bool) → F) :
    (ldEnc a).totalDegree ≤ m := by
  rw [ldEnc]
  refine MvPolynomial.totalDegree_finsetSum_le fun y _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_ind_le y

/-! ## The decoding map -/

variable [DecidableEq F]

/-- `Coded_H g`: read `g` off the subcube, replacing any value outside `H` by `0`. -/
def codedOn (H : Finset F) (g : MvPolynomial (Fin m) F) : (Fin m → Bool) → F :=
  fun y => if eval (pt y) g ∈ H then eval (pt y) g else 0

theorem codedOn_ldEnc {H : Finset F} {a : (Fin m → Bool) → F} (ha : ∀ y, a y ∈ H) :
    codedOn H (ldEnc a) = a := by
  funext y; simp [codedOn, ha y]

/-- The Boolean decoding map `Coded = Coded_{0,1}`. -/
def coded (g : MvPolynomial (Fin m) F) : (Fin m → Bool) → F :=
  codedOn {0, 1} g

/-- `Coded g` is always `{0,1}`-valued. -/
theorem coded_eq (g : MvPolynomial (Fin m) F) (y : Fin m → Bool) :
    coded g y = 0 ∨ coded g y = 1 := by
  by_cases h : eval (pt y) g ∈ ({0, 1} : Finset F)
  · have hv : eval (pt y) g = 0 ∨ eval (pt y) g = 1 := by simpa using h
    simpa only [coded, codedOn, if_pos h] using hv
  · exact Or.inl (by simp [coded, codedOn, h])

/-- Decoding preserves a polynomial evaluation that already equals a Boolean value. -/
theorem coded_eq_of_eval_eq_ofBool (g : MvPolynomial (Fin m) F) (y : Fin m → Bool)
    (b : Bool) (h : eval (pt y) g = ofBool b) : coded g y = ofBool b := by
  cases b <;> simp [coded, codedOn, h, ofBool]

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.Anticomm -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# When is a Pauli-test question tuple anticommuting?

The Pauli basis test samples `ω = (u_X, u_Z, r_X, r_Z)` and the two Pauli operators it asks
about commute or anticommute according to whether

`γ(ω) = tr_{q → 2} \bigl( (r_X · ind_m(u_X)) · (r_Z · ind_m(u_Z)) \bigr)`

vanishes. The paper's `fact:omega-anticomm-prob` says each case has probability at least
`(1 - 3md/q)/2`; this file is that fact.

`ind_m(x) ∈ 𝔽_q^{2^m}` is the vector of the subcube indicator polynomials of
`MIPRE/Foundations/LowDegree/Encoding.lean` evaluated at an *arbitrary* point `x`, and the
dot product of two of them is one low-degree encoding evaluated at the other point
(`indPair_eq_eval`). So the fact is Schwartz--Zippel --- the encoding is a nonzero polynomial,
because `ind_m(x)` is never the zero vector (`sum_indVec`, whose value is `1`) --- together with
the count of `r` in the kernel of a nonzero `𝔽`-linear functional (`card_filter_ker_mul`).

Two departures from the paper, both recorded in the blueprint's comments on the fact:

* **the wasteful factor is dropped.** The paper states
  `(1 - q^{-m})(1 - q^{-1})(1 - md/q)/2`, whose first factor came from a case distinction on
  `u_X = 0` that its own `\cnote` then removes as vacuous. The bound proved here is
  `(1 - (m+1)/q)/2`, which is sharper than the paper's final `(1 - 3md/q)/2` and needs no such
  factor.
* **individual degree, not total degree.** The low-degree encoding is multilinear, so the
  Schwartz--Zippel step costs `m/q` rather than the `md/q` the paper spends. The paper's form is
  recovered in `prob_anticommuting_ge` for `1 ≤ d`.
-/

noncomputable section

namespace MIPRE.LowDegree

open Finset MvPolynomial

/-! ## The indicator vector at an arbitrary point -/

section IndVec

variable {K : Type*} [CommRing K] {m : ℕ}

/-- `ind_m(x)`, the vector of the subcube indicator polynomials evaluated at `x`. For a subcube
point this is the standard basis vector at that point (`eval_ind`); the definition is what the
Pauli basis test uses at a general `x ∈ 𝔽_q^m`. -/
def indVec (x : Fin m → K) : (Fin m → Bool) → K := fun y => eval x (ind y)

theorem indVec_apply (x : Fin m → K) (y : Fin m → Bool) :
    indVec x y = ∏ i, if y i then x i else 1 - x i := by
  rw [indVec, ind, map_prod]
  exact Finset.prod_congr rfl fun i _ => by cases y i <;> simp

/-- **`ind_m(x)` has coordinate sum `1`**, hence is never the zero vector: the sum telescopes to
`∏_i (x_i + (1 - x_i)) = 1`. This is the observation the paper's `\cnote` adds, and it is what
makes the case distinction on `u_X = 0` unnecessary. -/
theorem sum_indVec (x : Fin m → K) : ∑ y, indVec x y = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
    (fun (i : Fin m) (b : Bool) => if b then x i else 1 - x i)
  rw [Fintype.piFinset_univ] at h
  have hone : ∀ i : Fin m, (∑ b : Bool, if b then x i else 1 - x i) = 1 := fun _ => by simp
  rw [Finset.prod_congr rfl fun i (_ : i ∈ univ) => hone i, Finset.prod_const_one] at h
  rw [Finset.sum_congr rfl fun y (_ : y ∈ univ) => indVec_apply x y]
  exact h.symm

theorem indVec_ne_zero [Nontrivial K] (x : Fin m → K) : indVec x ≠ 0 := by
  intro h
  have := sum_indVec x
  rw [h] at this
  simp at this

/-- The dot product `ind_m(x) · ind_m(z)`, which is the `γ` of the Pauli basis test up to the
scalars `r_X r_Z` and the trace. -/
def indPair (x z : Fin m → K) : K := ∑ y, indVec x y * indVec z y

/-- **The pairing is one low-degree encoding evaluated at the other point.** This is the
identity the paper's proof opens with, and it is what puts Schwartz--Zippel in reach. -/
theorem indPair_eq_eval (x z : Fin m → K) : indPair x z = eval z (ldEnc (indVec x)) := by
  rw [indPair, ldEnc, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_mul, eval_C]; rfl

theorem ldEnc_indVec_ne_zero [Nontrivial K] (x : Fin m → K) : ldEnc (indVec x) ≠ 0 := by
  intro h
  refine indVec_ne_zero x (funext fun y => ?_)
  have := eval_ldEnc (indVec x) y
  rw [h] at this
  simpa using this.symm

end IndVec

/-! ## The kernel of a nonzero linear functional -/

section Ker

/-! The kernel-index count is about a finite `𝔽`-vector space, not about a field extension: the
proof uses only the module structure and a vector off the kernel. It is stated that way because
the Weyl operators of `MIPRE/Foundations/Weyl.lean` need it on `n → 𝔽`, where the phase
`(-1)^{tr(a · b)}` is summed over a whole register rather than over a single field element. The
field-extension form below is the instance `V = K`. -/

section Module

variable {F V : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V]
  [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **A nonzero `𝔽`-linear functional on a finite `𝔽`-vector space has kernel of index `|𝔽|`.**
Every fibre is a translate of the kernel, and there are `|𝔽|` of them. -/
theorem card_filter_ker_mul' (τ : V →ₗ[F] F) (hτ : τ ≠ 0) :
    #{r ∈ (univ : Finset V) | τ r = 0} * Fintype.card F = Fintype.card V := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : V, τ v ≠ 0 := by
    by_contra h
    exact hτ (LinearMap.ext fun r => not_ne_iff.mp (fun hr => h ⟨r, hr⟩))
  -- every fibre has the same cardinality as the kernel
  have hfib : ∀ a : F, #{r ∈ (univ : Finset V) | τ r = a} = #{r ∈ (univ : Finset V) | τ r = 0} := by
    intro a
    refine Finset.card_bij' (fun r _ => r - (a / τ v) • v) (fun r _ => r + (a / τ v) • v)
      ?_ ?_ ?_ ?_ <;> intro r hr <;> simp only [Finset.mem_filter, Finset.mem_univ,
        true_and, map_sub, map_add, map_smul] at hr ⊢
    · rw [hr, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
    · rw [hr, smul_eq_mul, div_mul_cancel₀ _ hv, zero_add]
    · rw [sub_add_cancel]
    · rw [add_sub_cancel_right]
  have hcard : Fintype.card V = ∑ a : F, #{r ∈ (univ : Finset V) | τ r = a} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun r _ => Finset.mem_univ (τ r)
  rw [hcard, Finset.sum_congr rfl fun a (_ : a ∈ univ) => hfib a, Finset.sum_const,
    Finset.card_univ, mul_comm, smul_eq_mul]

end Module

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra F K]

omit [DecidableEq K] in
/-- **A nonzero `𝔽`-linear functional has kernel of index `|𝔽|`**: `card_filter_ker_mul'` at
`V = K`. -/
theorem card_filter_ker_mul (τ : K →ₗ[F] F) (hτ : τ ≠ 0) :
    #{r ∈ (univ : Finset K) | τ r = 0} * Fintype.card F = Fintype.card K := by
  classical
  exact card_filter_ker_mul' τ hτ

variable [FiniteDimensional F K] [Algebra.IsSeparable F K]

omit [DecidableEq K] in
/-- The trace against a fixed nonzero element is a nonzero functional, so its kernel is again
of index `|𝔽|`. -/
theorem card_filter_trace_mul (c : K) (hc : c ≠ 0) :
    #{r ∈ (univ : Finset K) | Algebra.trace F K (c * r) = 0} * Fintype.card F = Fintype.card K := by
  classical
  set τ : K →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.mulLeft F c) with hτdef
  have hτ : τ ≠ 0 := by
    obtain ⟨x, hx⟩ := Algebra.trace_surjective F K 1
    intro h
    have : τ (c⁻¹ * x) = 0 := by rw [h]; rfl
    rw [hτdef] at this
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, hx] at this
    exact one_ne_zero this
  rw [← card_filter_ker_mul τ hτ]
  congr 1

end Ker

/-! ## The fact -/

section Fact

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] {m d : ℕ}

omit [DecidableEq K] in
/-- Over `𝔽₂`, exactly half the field is off the kernel. -/
theorem two_mul_card_filter_trace_ne (hF : Fintype.card F = 2) (c : K) (hc : c ≠ 0) :
    2 * #{r ∈ (univ : Finset K) | Algebra.trace F K (c * r) ≠ 0} = Fintype.card K := by
  classical
  have h := card_filter_trace_mul (F := F) c hc
  rw [hF] at h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset K)) (p := fun r => Algebra.trace F K (c * r) = 0)
  rw [Finset.card_univ] at hsplit
  simp only [ne_eq]
  omega

/-- `γ(ω)`, the quantity of the Pauli basis test whose vanishing says that the two Pauli
operators of the tuple `ω = (u_X, u_Z, r_X, r_Z)` commute: the trace of the dot product of
`r_X · ind_m(u_X)` with `r_Z · ind_m(u_Z)`. -/
def acGamma (F : Type*) [Field F] [Algebra F K] (uX uZ : Fin m → K) (rX rZ : K) : F :=
  Algebra.trace F K (rX * rZ * indPair uX uZ)

/-- **The anticommuting tuples**, as a `Finset` of the sample space. -/
def acTuples (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra F K] (m : ℕ) :
    Finset ((Fin m → K) × (Fin m → K) × K × K) :=
  {ω ∈ univ | acGamma F ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ≠ 0}

/-- **The commuting tuples.** -/
def cTuples (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra F K] (m : ℕ) :
    Finset ((Fin m → K) × (Fin m → K) × K × K) :=
  {ω ∈ univ | acGamma F ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = 0}

/-- At a nonzero pairing value, half the `(r_X, r_Z)` with `r_X ≠ 0` are anticommuting. -/
theorem two_mul_card_pair (hF : Fintype.card F = 2) (uX uZ : Fin m → K)
    (hp : indPair uX uZ ≠ 0) :
    2 * #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 ≠ 0}
      = (Fintype.card K - 1) * Fintype.card K := by
  classical
  have hstep : ∀ rX : K, 2 * #{rZ ∈ (univ : Finset K) | acGamma F uX uZ rX rZ ≠ 0}
      = if rX = 0 then 0 else Fintype.card K := by
    intro rX
    by_cases h0 : rX = 0
    · have hz : ∀ rZ : K, acGamma F uX uZ (0 : K) rZ = 0 := by
        intro rZ; rw [acGamma]; simp
      simp [h0, hz]
    · rw [if_neg h0]
      have hc : rX * indPair uX uZ ≠ 0 := mul_ne_zero h0 hp
      have := two_mul_card_filter_trace_ne (F := F) hF (rX * indPair uX uZ) hc
      rw [← this]
      congr 2
      refine Finset.filter_congr fun rZ _ => ?_
      rw [acGamma, mul_right_comm]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
  have h1 : ∀ rX : K, 2 * ∑ rZ : K, (if acGamma F uX uZ rX rZ ≠ 0 then 1 else 0)
      = if rX = 0 then 0 else Fintype.card K := by
    intro rX
    rw [← Finset.card_filter]
    exact hstep rX
  rw [Finset.sum_congr rfl fun rX (_ : rX ∈ univ) => h1 rX]
  have hswap : ∀ rX : K, (if rX = 0 then 0 else Fintype.card K)
      = if rX ≠ 0 then Fintype.card K else 0 := fun rX => (ite_not _ _ _).symm
  rw [Finset.sum_congr rfl fun rX (_ : rX ∈ univ) => hswap rX, ← Finset.sum_filter,
    Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, smul_eq_mul]

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The anticommuting count, one question pair at a time. -/
theorem card_acTuples_eq :
    (acTuples (K := K) F m).card
      = ∑ uX : Fin m → K, ∑ uZ : Fin m → K,
          #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 ≠ 0} := by
  classical
  rw [acTuples, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uX _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun uZ _ => (Finset.card_filter _ _).symm

/-! ### The Schwartz--Zippel step -/

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- **The pairing vanishes at few `u_Z`.** `ind_m(u_X)` is a nonzero vector, so its low-degree
encoding is a nonzero *multilinear* polynomial and Schwartz--Zippel costs `m/q`, not `md/q`. -/
theorem card_indPair_eq_zero_mul_le (uX : Fin m → K) :
    (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ = 0} : ℝ) * Fintype.card K
      ≤ (m : ℝ) * (Fintype.card K : ℝ) ^ m := by
  classical
  have hQ : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast Fintype.card_pos
  have hfilter : #{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ = 0}
      = (agree (ldEnc (indVec uX)) 0).card := by
    congr 1
    refine Finset.filter_congr fun uZ _ => ?_
    rw [indPair_eq_eval]
    simp
  have hsz := prob_agree_le_individualDegree (f := ldEnc (indVec uX)) (g := 0)
    (ldEnc_indVec_ne_zero uX) (d := 1) (degreeOf_ldEnc_le _) (fun i => by simp)
  rw [← hfilter] at hsz
  rw [div_le_div_iff₀ (by positivity) hQ] at hsz
  push_cast at hsz
  calc (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ = 0} : ℝ) * Fintype.card K
      ≤ (m : ℝ) * 1 * (Fintype.card K : ℝ) ^ m := hsz
    _ = (m : ℝ) * (Fintype.card K : ℝ) ^ m := by ring

/-! ### The two counts -/

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The anticommuting pairs `(r_X, r_Z)` are at least half of those with `r_X ≠ 0`, and the
pairing is nonzero for all but a `m/q` fraction of the `u_Z`. -/
theorem le_two_mul_card_acTuples (hF : Fintype.card F = 2) :
    ((Fintype.card K : ℝ) - 1) * ((Fintype.card K : ℝ) - m) * (Fintype.card K : ℝ) ^ (2 * m)
      ≤ 2 * ((acTuples (K := K) F m).card : ℝ) := by
  classical
  set Q : ℕ := Fintype.card K with hQdef
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hQ1
  -- the natural-number count, one `u_X` at a time
  have hrow : ∀ uX : Fin m → K, (Q - 1) * Q * #{uZ ∈ (univ : Finset (Fin m → K)) |
      indPair uX uZ ≠ 0}
      ≤ ∑ uZ : Fin m → K, 2 * #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 ≠ 0} := by
    intro uX
    have hsub : ∑ uZ ∈ {uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ ≠ 0},
        2 * #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 ≠ 0}
        ≤ ∑ uZ : Fin m → K,
            2 * #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 ≠ 0} :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [Finset.sum_congr rfl fun uZ huZ => two_mul_card_pair hF uX uZ
      (by simpa using (Finset.mem_filter.mp huZ).2), Finset.sum_const, smul_eq_mul, mul_comm]
  -- sum over `u_X`, in the reals
  have hnat : (Q - 1) * Q * (∑ uX : Fin m → K, #{uZ ∈ (univ : Finset (Fin m → K)) |
      indPair uX uZ ≠ 0}) ≤ 2 * (acTuples (K := K) F m).card := by
    rw [card_acTuples_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun uX _ =>
      (hrow uX).trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  -- each row: `Q · N ≥ Q^{m+1} − m Q^m`
  have hrowR : ∀ uX : Fin m → K, (Q : ℝ) ^ (m + 1) - (m : ℝ) * (Q : ℝ) ^ m
      ≤ (Q : ℝ) * (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ ≠ 0} : ℝ) := by
    intro uX
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin m → K))) (p := fun uZ => indPair uX uZ = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
    have hZ := card_indPair_eq_zero_mul_le uX
    have hcast : (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ = 0} : ℝ)
        + (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ ≠ 0} : ℝ) = (Q : ℝ) ^ m := by
      simp only [ne_eq]
      exact_mod_cast hsplit
    rw [pow_succ]
    nlinarith [hZ, hcast]
  have hsum : (Q : ℝ) ^ m * ((Q : ℝ) ^ (m + 1) - (m : ℝ) * (Q : ℝ) ^ m)
      ≤ (Q : ℝ) * (∑ uX : Fin m → K, (#{uZ ∈ (univ : Finset (Fin m → K)) |
          indPair uX uZ ≠ 0} : ℝ)) := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun uX _ => hrowR uX)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  -- assemble
  have hnatR : ((Q : ℝ) - 1) * (Q : ℝ) * (∑ uX : Fin m → K,
      (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ ≠ 0} : ℝ))
      ≤ 2 * ((acTuples (K := K) F m).card : ℝ) := by
    have h := hnat
    have hc : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
      have : (1 : ℕ) ≤ Q := le_of_lt hQ1
      push_cast [this]
      ring
    calc ((Q : ℝ) - 1) * (Q : ℝ) * (∑ uX : Fin m → K,
        (#{uZ ∈ (univ : Finset (Fin m → K)) | indPair uX uZ ≠ 0} : ℝ))
        = (((Q - 1) * Q * (∑ uX : Fin m → K, #{uZ ∈ (univ : Finset (Fin m → K)) |
            indPair uX uZ ≠ 0}) : ℕ) : ℝ) := by push_cast [hc]; ring
      _ ≤ ((2 * (acTuples (K := K) F m).card : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * ((acTuples (K := K) F m).card : ℝ) := by push_cast; ring
  have hQ1R : (0 : ℝ) ≤ (Q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_of_lt hQ1
    linarith
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hsum hQ1R) ?_)
  · rw [two_mul, pow_add]
    ring
  · refine le_trans (le_of_eq ?_) hnatR
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun uX _ => by ring

omit [DecidableEq K] in
/-- Over `𝔽₂`, exactly half the field is in the kernel. -/
theorem two_mul_card_filter_trace_eq (hF : Fintype.card F = 2) (c : K) (hc : c ≠ 0) :
    2 * #{r ∈ (univ : Finset K) | Algebra.trace F K (c * r) = 0} = Fintype.card K := by
  have h := card_filter_trace_mul (F := F) c hc
  rw [hF] at h
  omega

/-- The same lower bound for the commuting pairs, and this time at *every* `(u_X, u_Z)`: when
the pairing vanishes every pair is commuting, and otherwise the `r_X ≠ 0` pairs already supply
half of `(q-1) q`. -/
theorem le_two_mul_card_pair_c (hF : Fintype.card F = 2) (uX uZ : Fin m → K) :
    (Fintype.card K - 1) * Fintype.card K
      ≤ 2 * #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 = 0} := by
  classical
  have hstep : ∀ rX : K, (if rX = 0 then 0 else Fintype.card K)
      ≤ 2 * #{rZ ∈ (univ : Finset K) | acGamma F uX uZ rX rZ = 0} := by
    intro rX
    by_cases h0 : rX = 0
    · simp [h0]
    · rw [if_neg h0]
      by_cases hp : indPair uX uZ = 0
      · have hz : ∀ rZ : K, acGamma F uX uZ rX rZ = 0 := by
          intro rZ; rw [acGamma, hp]; simp
        have hall : {rZ ∈ (univ : Finset K) | acGamma F uX uZ rX rZ = 0} = univ :=
          Finset.filter_eq_self.mpr fun rZ _ => hz rZ
        rw [hall, Finset.card_univ]
        have h1 : 1 ≤ Fintype.card K := Nat.one_le_of_lt Fintype.one_lt_card
        omega
      · have hc : rX * indPair uX uZ ≠ 0 := mul_ne_zero h0 hp
        have := two_mul_card_filter_trace_eq (F := F) hF (rX * indPair uX uZ) hc
        rw [← this]
        refine le_of_eq ?_
        congr 2
        refine Finset.filter_congr fun rZ _ => ?_
        rw [acGamma, mul_right_comm]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
  have h1 : ∀ rX : K, (if rX = 0 then 0 else Fintype.card K)
      ≤ 2 * ∑ rZ : K, (if acGamma F uX uZ rX rZ = 0 then 1 else 0) := by
    intro rX
    rw [← Finset.card_filter]
    exact hstep rX
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun rX (_ : rX ∈ univ) => h1 rX)
  have hswap : ∀ rX : K, (if rX = 0 then 0 else Fintype.card K)
      = if rX ≠ 0 then Fintype.card K else 0 := fun rX => (ite_not _ _ _).symm
  rw [Finset.sum_congr rfl fun rX (_ : rX ∈ univ) => hswap rX, ← Finset.sum_filter,
    Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, smul_eq_mul, mul_comm]

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
theorem card_cTuples_eq :
    (cTuples (K := K) F m).card
      = ∑ uX : Fin m → K, ∑ uZ : Fin m → K,
          #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 = 0} := by
  classical
  rw [cTuples, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uX _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun uZ _ => (Finset.card_filter _ _).symm

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
theorem le_two_mul_card_cTuples (hF : Fintype.card F = 2) :
    ((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ) ^ (2 * m + 1)
      ≤ 2 * ((cTuples (K := K) F m).card : ℝ) := by
  classical
  set Q : ℕ := Fintype.card K with hQdef
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hnat : (Q - 1) * Q * Q ^ m * Q ^ m ≤ 2 * (cTuples (K := K) F m).card := by
    rw [card_cTuples_eq, Finset.mul_sum]
    have hrow : ∀ uX : Fin m → K, (Q - 1) * Q * Q ^ m
        ≤ ∑ uZ : Fin m → K, 2 * #{c ∈ (univ : Finset (K × K)) |
            acGamma F uX uZ c.1 c.2 = 0} := by
      intro uX
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun uZ _ => le_two_mul_card_pair_c hF uX uZ)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    calc (Q - 1) * Q * Q ^ m * Q ^ m
        = ∑ _uX : Fin m → K, (Q - 1) * Q * Q ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ uX : Fin m → K, 2 * ∑ uZ : Fin m → K,
            #{c ∈ (univ : Finset (K × K)) | acGamma F uX uZ c.1 c.2 = 0} :=
          Finset.sum_le_sum fun uX _ =>
            (hrow uX).trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  have hc : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
    have : (1 : ℕ) ≤ Q := le_of_lt hQ1
    push_cast [this]
    ring
  calc ((Q : ℝ) - 1) * (Q : ℝ) ^ (2 * m + 1)
      = (((Q - 1) * Q * Q ^ m * Q ^ m : ℕ) : ℝ) := by
        push_cast [hc]
        rw [two_mul, pow_succ, pow_add]
        ring
    _ ≤ ((2 * (cTuples (K := K) F m).card : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * ((cTuples (K := K) F m).card : ℝ) := by push_cast; ring

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- **The two cases partition the sample space.** This is what makes the pair of bounds below
informative rather than merely true: they add to at least `1 - (m+2)/q`, so neither set can be
much more than half, and in particular neither is everything. -/
theorem card_acTuples_add_card_cTuples :
    (acTuples (K := K) F m).card + (cTuples (K := K) F m).card
      = Fintype.card K ^ (2 * m + 2) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((Fin m → K) × (Fin m → K) × K × K)))
    (p := fun ω => acGamma F ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = 0)
  rw [Finset.card_univ] at h
  have hcard : Fintype.card ((Fin m → K) × (Fin m → K) × K × K)
      = Fintype.card K ^ (2 * m + 2) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [two_mul, pow_succ, pow_succ, pow_add]
    ring
  rw [hcard] at h
  rw [acTuples, cTuples]
  simp only [ne_eq]
  omega

/-! ### The fact -/

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- **`fact:omega-anticomm-prob`, sharp form**: an anticommuting tuple has probability at least
`(1 - (m+1)/q)/2`. -/
theorem prob_anticommuting_ge_sharp (hF : Fintype.card F = 2) :
    (1 - ((m : ℝ) + 1) / Fintype.card K) / 2
      ≤ ((acTuples (K := K) F m).card : ℝ) / (Fintype.card K : ℝ) ^ (2 * m + 2) := by
  set Q : ℕ := Fintype.card K with hQdef
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hQ1
  have hpow : (0 : ℝ) < (Q : ℝ) ^ (2 * m + 2) := by positivity
  have hmain := le_two_mul_card_acTuples (F := F) (K := K) (m := m) hF
  rw [div_le_div_iff₀ (by norm_num) hpow]
  have hexp : (Q : ℝ) ^ (2 * m + 2) = (Q : ℝ) ^ (2 * m) * (Q : ℝ) * (Q : ℝ) := by
    rw [pow_succ, pow_succ]
  have h2m : (0 : ℝ) ≤ (Q : ℝ) ^ (2 * m) := by positivity
  have hfield : (1 - ((m : ℝ) + 1) / (Q : ℝ)) * (Q : ℝ) ^ (2 * m + 2)
      = (Q : ℝ) ^ (2 * m) * ((Q : ℝ) * (Q : ℝ) - ((m : ℝ) + 1) * (Q : ℝ)) := by
    rw [hexp]
    field_simp
  rw [hfield]
  nlinarith [hmain, h2m, Nat.cast_nonneg (α := ℝ) m]

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- **`fact:omega-anticomm-prob`, commuting case**: a commuting tuple has probability at least
`(1 - 1/q)/2`, with no `m` at all. -/
theorem prob_commuting_ge_sharp (hF : Fintype.card F = 2) :
    (1 - 1 / (Fintype.card K : ℝ)) / 2
      ≤ ((cTuples (K := K) F m).card : ℝ) / (Fintype.card K : ℝ) ^ (2 * m + 2) := by
  set Q : ℕ := Fintype.card K with hQdef
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hQ1
  have hpow : (0 : ℝ) < (Q : ℝ) ^ (2 * m + 2) := by positivity
  have hmain := le_two_mul_card_cTuples (F := F) (K := K) (m := m) hF
  rw [div_le_div_iff₀ (by norm_num) hpow]
  have hfield : (1 - 1 / (Q : ℝ)) * (Q : ℝ) ^ (2 * m + 2)
      = ((Q : ℝ) - 1) * (Q : ℝ) ^ (2 * m + 1) := by
    rw [pow_succ]
    field_simp
  rw [hfield]
  linarith [hmain]

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- **`fact:omega-anticomm-prob`** in the paper's shape: both cases have probability at least
`(1 - 3md/q)/2`. The hypotheses `1 ≤ m` and `1 ≤ d` are what makes `m + 1 ≤ 3md`; the sharp
forms above need neither. -/
theorem prob_anticommuting_ge (hF : Fintype.card F = 2) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (1 - 3 * (m : ℝ) * d / Fintype.card K) / 2
      ≤ ((acTuples (K := K) F m).card : ℝ) / (Fintype.card K : ℝ) ^ (2 * m + 2) := by
  have hQ : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (Fintype.one_lt_card (α := K))
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hstep : (m : ℝ) + 1 ≤ 3 * (m : ℝ) * d := by nlinarith
  have hdiv : ((m : ℝ) + 1) / (Fintype.card K : ℝ)
      ≤ 3 * (m : ℝ) * d / (Fintype.card K : ℝ) := by
    rw [div_le_div_iff₀ hQ hQ]
    exact mul_le_mul_of_nonneg_right hstep hQ.le
  refine le_trans ?_ (prob_anticommuting_ge_sharp (F := F) (K := K) (m := m) hF)
  linarith

omit [DecidableEq K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The commuting case in the paper's shape. -/
theorem prob_commuting_ge (hF : Fintype.card F = 2) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (1 - 3 * (m : ℝ) * d / Fintype.card K) / 2
      ≤ ((cTuples (K := K) F m).card : ℝ) / (Fintype.card K : ℝ) ^ (2 * m + 2) := by
  have hQ : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (Fintype.one_lt_card (α := K))
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hstep : (1 : ℝ) ≤ 3 * (m : ℝ) * d := by nlinarith
  have hdiv : (1 : ℝ) / (Fintype.card K : ℝ)
      ≤ 3 * (m : ℝ) * d / (Fintype.card K : ℝ) := by
    rw [div_le_div_iff₀ hQ hQ]
    exact mul_le_mul_of_nonneg_right hstep hQ.le
  refine le_trans ?_ (prob_commuting_ge_sharp (F := F) (K := K) (m := m) hF)
  linarith

end Fact

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.SelfDualize -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Self-dualization in characteristic two

The step that turns a normal basis into a *self-dual* normal basis (blueprint
`lem:self-dual-basis`, ledger nodes `1.1.6.1.7` and `1.1.6.1.8`).

Written in the group algebra, where the whole step is two short lemmas. If `α` is a normal
element of `K / F` with Galois group `G`, the Gram matrix of its orbit is circulant, i.e. it is
the element `c ∈ F[G]` with `c g = tr(α · g α)`; it is a unit, and it is fixed by the involution
`τ` induced by `g ↦ g⁻¹`. Replacing `α` by `a • α` replaces `c` by `a · τ a · c`, so a self-dual
normal basis is exactly a solution `a` of `a · τ a = c⁻¹`.

* `exists_mul_involute_eq` — that equation is solvable in any commutative ring on which
  squaring is bijective: take the square root of the right-hand side, which is unique and
  therefore fixed by `τ` because the right-hand side is.
* `sq_bijective` — and squaring *is* bijective on `F[G]` when `F` is a finite field of
  characteristic two and `G` is a finite abelian group of odd order, because squaring is then
  the composite of the Frobenius of `F` on coefficients with the doubling bijection of `G` on
  indices.

Between them they replace the circulant Gram manipulation the campaign's two nodes carry.
Nothing here is about fields yet: `MIPRE/Foundations/LowDegree/SelfDual.lean` has the
definitions `IsSelfDualBasis` and `IsNormalBasis`, and assembling these lemmas into a basis is
the remaining work of issue #105.
-/

namespace MIPRE.LowDegree

open Finset

/-! ## The equation `a · τ a = u` -/

/-- **Self-dualization, abstractly.** In a commutative ring on which squaring is bijective,
every element fixed by a ring involution is of the form `a · τ a`. The square root of `u` is
unique, and `τ` of it is another square root, so it is fixed by `τ` as well. -/
theorem exists_mul_involute_eq {R : Type*} [CommRing R] (τ : R ≃+* R)
    (hinj : ∀ x y : R, x * x = y * y → x = y) (hsurj : ∀ y : R, ∃ x : R, x * x = y)
    {u : R} (hu : τ u = u) : ∃ a : R, a * τ a = u := by
  obtain ⟨b, hb⟩ := hsurj u
  have hbτ : τ b = b := hinj _ _ (by rw [← map_mul, hb, hu, ← hb])
  exact ⟨b, by rw [hbτ, hb]⟩

/-! ## Squaring on a group algebra of odd order in characteristic two -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In a finite abelian group of odd order, doubling is injective. -/
theorem add_self_injective (hG : Odd (Fintype.card G)) :
    Function.Injective fun g : G => g + g := by
  intro a b hab
  simp only at hab
  have h2 : (a - b) + (a - b) = 0 := by
    have e : (a - b) + (a - b) = (a + a) - (b + b) := by abel
    rw [e, hab, sub_self]
  have hord : addOrderOf (a - b) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h2)
  have hcard : addOrderOf (a - b) ∣ Fintype.card G := addOrderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hG
  have hdvd : addOrderOf (a - b) ∣ 1 := hcop ▸ Nat.dvd_gcd hord hcard
  exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))

/-- In a finite abelian group of odd order, doubling is bijective. -/
theorem add_self_bijective (hG : Odd (Fintype.card G)) :
    Function.Bijective fun g : G => g + g :=
  Finite.injective_iff_bijective.mp (add_self_injective hG)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq G]

omit [Fintype G] [Fintype F] [DecidableEq G] in
theorem two_eq_zero (hF : CharP F 2) : (2 : AddMonoidAlgebra F G) = 0 := by
  have : ((2 : ℕ) : F) = 0 := by
    have := hF
    exact CharP.cast_eq_zero F 2
  rw [show (2 : AddMonoidAlgebra F G) = AddMonoidAlgebra.single 0 (2 : F) from rfl,
    show (2 : F) = ((2 : ℕ) : F) from by norm_num, this, AddMonoidAlgebra.single_zero]

/-- In characteristic two, squaring is additive. -/
theorem add_mul_self_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) :
    (x + y) * (x + y) = x * x + y * y := by
  have e : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by ring
  rw [e, h2, zero_mul, add_zero]

omit [Fintype F] in
/-- The coefficient of a square, at a doubled index: squaring `F[G]` is the Frobenius of `F`
on coefficients composed with doubling on indices. -/
theorem coeff_mul_self (hF : CharP F 2) (hG : Odd (Fintype.card G))
    (z : AddMonoidAlgebra F G) (g : G) :
    (z * z).coeff (g + g) = z.coeff g * z.coeff g := by
  have h2 : (2 : F) = 0 := by
    have := hF
    have := CharP.cast_eq_zero F 2
    rwa [show ((2 : ℕ) : F) = (2 : F) from by norm_num] at this
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [add_mul_self_char_two (two_eq_zero (G := G) hF), AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have : ∀ a b : F, (a + b) * (a + b) = a * a + b * b :=
        add_mul_self_char_two h2
      rw [this]
  | single m r =>
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : m = g
      · simp [h]
      · rw [if_neg h, if_neg (fun he => h (add_self_injective hG he)), mul_zero]

/-- **Squaring is bijective on `F[G]`** when `F` has characteristic two and `G` is a finite
abelian group of odd order. -/
theorem mul_self_bijective (hF : CharP F 2) (hG : Odd (Fintype.card G)) :
    Function.Bijective fun x : AddMonoidAlgebra F G => x * x := by
  have : Finite (AddMonoidAlgebra F G) :=
    Finite.of_injective AddMonoidAlgebra.coeff AddMonoidAlgebra.coeff_injective
  refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
  have hz : (x - y) * (x - y) = 0 := by
    have e : (x - y) * (x - y) = x * x - y * y - 2 * (x * y) + 2 * (y * y) := by ring
    rw [e, hxy, sub_self, two_eq_zero (G := G) hF, zero_mul, zero_mul, zero_sub, neg_zero,
      add_zero]
  refine sub_eq_zero.mp (AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_))
  have := coeff_mul_self hF hG (x - y) g
  rw [hz] at this
  simpa using (mul_self_eq_zero.mp this.symm)

/-- **Self-dualization in the group algebra**: if `F` has characteristic two and `G` is a
finite abelian group of odd order, every element of `F[G]` fixed by a ring involution `τ` is
of the form `a · τ a`. -/
theorem exists_mul_involute_eq_of_charTwo (hF : CharP F 2) (hG : Odd (Fintype.card G))
    (τ : AddMonoidAlgebra F G ≃+* AddMonoidAlgebra F G) {u : AddMonoidAlgebra F G}
    (hu : τ u = u) : ∃ a : AddMonoidAlgebra F G, a * τ a = u :=
  exists_mul_involute_eq τ (fun _ _ h => (mul_self_bijective hF hG).injective h)
    (fun y => (mul_self_bijective hF hG).surjective y) hu

/-! ## An explicit square root over the binary field -/

/-- Square root in a binary group algebra: the coefficient at `g` is read from `g + g`.
For an odd-order group this is a permutation of the coefficient vector. In particular,
this step needs neither factorization nor exponentiation in the group of units. -/
noncomputable def binarySquareRoot (z : AddMonoidAlgebra (ZMod 2) G) : AddMonoidAlgebra (ZMod 2) G :=
  .ofCoeff (Finsupp.onFinset univ (fun g => z.coeff (g + g)) (fun g _ => mem_univ g))

omit [DecidableEq G] in
@[simp] theorem coeff_binarySquareRoot (z : AddMonoidAlgebra (ZMod 2) G) (g : G) :
    (binarySquareRoot z).coeff g = z.coeff (g + g) := by
  simp [binarySquareRoot]

/-- The explicit coefficient permutation really is the square root. -/
theorem binarySquareRoot_mul_self (hG : Odd (Fintype.card G))
    (z : AddMonoidAlgebra (ZMod 2) G) : binarySquareRoot z * binarySquareRoot z = z := by
  apply AddMonoidAlgebra.coeff_injective
  ext h
  obtain ⟨g, rfl⟩ := (add_self_bijective hG).surjective h
  rw [coeff_mul_self inferInstance hG, coeff_binarySquareRoot]
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  exact hsq _

/-- Explicit self-dualization once the inverse Gram element `u` has been computed. -/
theorem binarySquareRoot_mul_involute (hG : Odd (Fintype.card G))
    (τ : AddMonoidAlgebra (ZMod 2) G ≃+* AddMonoidAlgebra (ZMod 2) G)
    {u : AddMonoidAlgebra (ZMod 2) G} (hu : τ u = u) :
    binarySquareRoot u * τ (binarySquareRoot u) = u := by
  have hτ : τ (binarySquareRoot u) = binarySquareRoot u :=
    (mul_self_bijective inferInstance hG).injective (by
      rw [← map_mul, binarySquareRoot_mul_self hG, hu])
  rw [hτ, binarySquareRoot_mul_self hG]

end MIPRE.LowDegree

end

/- MIPRE.Foundations.LowDegree.BinaryFiniteFieldDegree -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Finite-field membership and exact degree in power-of-two extensions -/

noncomputable section

namespace MIPRE.LowDegree.BinaryFiniteField

open Polynomial

/-- The fixed points of the base field's cardinality power are exactly that field. -/
theorem mem_range_iff_pow_card {K L : Type*} [Field K] [Field L] [Finite K]
    [Algebra K L] (x : L) :
    x ∈ (algebraMap K L).range ↔ x ^ Nat.card K = x := by
  constructor
  · rintro ⟨y, rfl⟩
    have : Fintype K := Fintype.ofFinite K
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · intro hx
    apply (Polynomial.splits_X_pow_nat_card_sub_X (K := K)).mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero K (Finite.one_lt_card))
    change eval x ((X ^ Nat.card K - X : K[X]).map (algebraMap K L)) = 0
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub,
      eval_pow, eval_X, sub_eq_zero]
    exact hx

/-- In a binary extension of degree `2^(t+1)`, every element outside the
index-two subfield has the full extension degree. -/
theorem minpoly_natDegree_of_not_mem_range {K L : Type*} [Field K] [Field L]
    [Finite K] [Algebra K L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    (t : ℕ) (hK : Nat.card K = 2 ^ (2 ^ t))
    (hL : Module.finrank (ZMod 2) L = 2 ^ (t + 1)) (x : L)
    (hx : x ∉ (algebraMap K L).range) :
    (minpoly (ZMod 2) x).natDegree = 2 ^ (t + 1) := by
  have hi : IsIntegral (ZMod 2) x := IsIntegral.of_finite (ZMod 2) x
  have hd : (minpoly (ZMod 2) x).natDegree ∣ 2 ^ (t + 1) := hL ▸ minpoly.degree_dvd hi
  obtain ⟨j, hj, hdeg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  by_cases heq : j = t + 1
  · simpa [heq] using hdeg
  have hjt : j ≤ t := by omega
  have hd' : (minpoly (ZMod 2) x).natDegree ∣ 2 ^ t := by
    rw [hdeg]
    exact pow_dvd_pow 2 hjt
  have hp := (minpoly.irreducible hi).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd'
  have hpzero : aeval x (X ^ (Nat.card (ZMod 2)) ^ (2 ^ t) - X : (ZMod 2)[X]) = 0 := by
    exact (minpoly.dvd_iff).1 hp
  have hfix : x ^ Nat.card K = x := by
    simpa only [map_sub, map_pow, aeval_X, Nat.card_eq_fintype_card, ZMod.card,
      sub_eq_zero, hK] using hpzero
  exact False.elim (hx ((mem_range_iff_pow_card x).2 hfix))

end MIPRE.LowDegree.BinaryFiniteField

end

end

/- MIPRE.Foundations.LowDegree.LineRestrict -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# Restricting a polynomial to a line

The expansion stage's line measurements are indexed by the *restriction to a line* of the
low-degree encoding of the ancilla's measurement outcome. This file is that operation: substitute
the affine parametrization `t -> u0 + t . w` into a multivariate polynomial and read off the
univariate coefficients.

Two facts are all the consumers need:

* `eval_lineRestrict` --- evaluating the restriction at `t` is evaluating the polynomial at the
  point `u0 + t . w`, so the restriction carries the same information along the line;
* `natDegree_lineRestrict_le` --- the restriction has degree at most the total degree, so a
  multilinear polynomial in `m` variables restricts to degree at most `m` and the coefficient
  vector fits in a `LinePoly F m`.

`lineCoeffs` packages the coefficients as the `LinePoly` the games use, and `eval_lineCoeffs`
is the composite of the two.
-/

noncomputable section

namespace MIPRE.LowDegree

open Finset

variable {F : Type*} [Field F] {m : ℕ}

/-- **The restriction of a multivariate polynomial to the line** `t ↦ u₀ + t • w`, as a
univariate polynomial. -/
def lineRestrict (u₀ w : Fin m → F) (p : MvPolynomial (Fin m) F) : Polynomial F :=
  MvPolynomial.aeval (fun i => Polynomial.C (u₀ i) + Polynomial.X * Polynomial.C (w i)) p

@[simp] theorem lineRestrict_zero (u₀ w : Fin m → F) :
    lineRestrict u₀ w (0 : MvPolynomial (Fin m) F) = 0 := by
  rw [lineRestrict, map_zero]

/-- **Evaluating the restriction is evaluating along the line.** -/
theorem eval_lineRestrict (u₀ w : Fin m → F) (p : MvPolynomial (Fin m) F) (t : F) :
    (lineRestrict u₀ w p).eval t = MvPolynomial.eval (u₀ + t • w) p := by
  have key : ((Polynomial.aeval t).comp (MvPolynomial.aeval
      (fun i => Polynomial.C (u₀ i) + Polynomial.X * Polynomial.C (w i))) :
        MvPolynomial (Fin m) F →ₐ[F] F) = MvPolynomial.aeval (u₀ + t • w) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp
    ring
  simpa [lineRestrict] using congrArg (fun φ => φ p) key

/-- **The restriction has degree at most the total degree.** -/
theorem natDegree_lineRestrict_le (u₀ w : Fin m → F) (p : MvPolynomial (Fin m) F) :
    (lineRestrict u₀ w p).natDegree ≤ p.totalDegree := by
  have hlin : ∀ a b : F, (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
    intro a b
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans Polynomial.natDegree_mul_le (by simp)
  rw [lineRestrict, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h0 : (algebraMap F (Polynomial F) (p.coeff d)).natDegree = 0 := by
    simp [Polynomial.algebraMap_eq]
  rw [h0, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hd)
  calc ((Polynomial.C (u₀ i) + Polynomial.X * Polynomial.C (w i)) ^ d i).natDegree
      ≤ d i * (Polynomial.C (u₀ i) + Polynomial.X * Polynomial.C (w i)).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hlin _ _)
    _ = d i := mul_one _

/-- **On an axis-parallel line the restriction has degree at most the individual degree in that
coordinate.** Along `u_0 + t e_j` only the `j`-th variable moves, so every other substitution is a
constant and the degree in `t` is the degree of `p` in `X_j`. This is what makes a *multilinear*
encoding restrict to an affine function of the line parameter. -/
theorem natDegree_lineRestrict_single_le (u₀ : Fin m → F) (j : Fin m)
    (p : MvPolynomial (Fin m) F) :
    (lineRestrict u₀ (Pi.single j 1) p).natDegree ≤ p.degreeOf j := by
  classical
  rw [lineRestrict, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun dd hdd => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h0 : (algebraMap F (Polynomial F) (p.coeff dd)).natDegree = 0 := by
    simp [Polynomial.algebraMap_eq]
  rw [h0, zero_add]
  have hterm : ∀ i : Fin m,
      (((Polynomial.C (u₀ i) + Polynomial.X
          * Polynomial.C ((Pi.single j 1 : Fin m → F) i)) ^ dd i) : Polynomial F).natDegree
        ≤ if i = j then dd i else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine le_trans Polynomial.natDegree_pow_le ?_
      refine le_trans (Nat.mul_le_mul_left _ ?_) (le_of_eq (mul_one _))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · rw [if_neg hij, Pi.single_eq_of_ne hij, map_zero, mul_zero, add_zero, ← Polynomial.C_pow,
        Polynomial.natDegree_C]
  refine le_trans (le_trans (Polynomial.natDegree_prod_le _ _)
    (Finset.sum_le_sum fun i _ => hterm i)) ?_
  rw [Finset.sum_ite_eq' dd.support j (fun i => dd i)]
  by_cases hj : j ∈ dd.support
  · rw [if_pos hj]
    exact MvPolynomial.monomial_le_degreeOf j hdd
  · rw [if_neg hj]
    exact Nat.zero_le _

/-- **The coefficient vector of the restriction, evaluated at `t`.** This is the form the games
use: a polynomial of degree at most `n` is a vector of `n + 1` coefficients, and evaluating that
vector at `t` is evaluating the polynomial along the line. -/
theorem sum_coeff_lineRestrict {n : ℕ} {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ n)
    (u₀ w : Fin m → F) (t : F) :
    ∑ i : Fin (n + 1), (lineRestrict u₀ w p).coeff (i : ℕ) * t ^ (i : ℕ)
      = MvPolynomial.eval (u₀ + t • w) p := by
  rw [← eval_lineRestrict u₀ w p t, Fin.sum_univ_eq_sum_range
    (fun i => (lineRestrict u₀ w p).coeff i * t ^ i) (n + 1)]
  exact (Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le ((natDegree_lineRestrict_le u₀ w p).trans hp)) t).symm

end MIPRE.LowDegree

end

end


