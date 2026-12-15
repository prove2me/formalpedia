-- Prove2me | Definitions.hex_fc.hex_fb.Def_NCTBatch037
-- name    : NCTBatch037
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:09:17.787901+00:00
-- url     : https://prove2.me/theorems/fcfbe335-b950-5dce-a148-c7adcd475d1c
-- title:
--   A finite game for the classical low individual degree test
-- statement:
--   The game compares answers at points with univariate restrictions of a polynomial. Affine changes of the line parameter transport answers. Coefficient vectors give a finite description of the candidate polynomials at bounded individual degree.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/LIDT/Coefficients.lean
--   Companion modules in the same revision include MIPRE.Background.LIDT.Game, MIPRE.Background.LIDT.Adapter.Reparam.

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Degree
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_47.hex_74.Def_NCTBatch025

/- MIPRE.Background.LIDT.Game -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The classical low individual degree test

The `(m, q, d)`-low individual degree test of Ji, Natarajan, Vidick, Wright and Yuen,
*Quantum soundness of the classical low individual degree test* (arXiv:2009.12982,
Figure 1), as a two-player game `MIPRE.LIDT.lidtGame` over a finite field `F` with `q`
elements. With probability `1/3` each, the verifier runs one of three sub-tests, on a
uniform point `u ∈ F^m`:

* *axis-parallel lines*: one player (chosen at random) receives the line through `u` in a
  uniform coordinate direction and answers a univariate polynomial `f` of degree `≤ d`,
  the other receives `u` and answers `a ∈ F`; accept iff `f(u) = a`;
* *self-consistency*: both receive `u`, accept iff the answers agree;
* *diagonal lines*: as the first test, with the line through `u` in a direction `v`
  uniform among the vectors whose coordinates beyond a uniform index `j` vanish (`v = 0`,
  a singleton line, is allowed), and a polynomial of degree `≤ m·d`.

Polynomials are represented by their coefficients (`LinePoly`), so that the alphabets are
finite types without further ado. A line is a pair `(base, direction)`; the verifier only
ever asks the *canonical* presentation `Line.through u v` of a line (direction rescaled so
that its first nonzero coordinate is `1`, base point moved so that this coordinate is
`0`), so that a line is the same question however it was sampled. Line answers are
polynomials in the parameter `t` of `base + t • direction`, and are evaluated at the
parameter `Line.param ℓ u` of the sampled point. The question distribution is the
push-forward of the verifier's random choices `Sample`.
-/

namespace MIPRE.LIDT

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)

/-- Points of `F^m`. -/
abbrev Point := Fin m → F

/-- Univariate polynomials over `F` of degree at most `n`, given by their coefficients. -/
abbrev LinePoly (n : ℕ) := Fin (n + 1) → F

/-- Evaluation of a polynomial of degree at most `n`. -/
def LinePoly.eval {F : Type*} [Field F] {n : ℕ} (f : LinePoly F n) (t : F) : F :=
  ∑ i, f i * t ^ (i : ℕ)

/-- Evaluation is additive in the coefficient vector. The expansion stage's line measurements are
convolutions --- sums of polynomials --- and this is what lets them be evaluated term by term. -/
theorem LinePoly.eval_add {F : Type*} [Field F] {n : ℕ} (f g : LinePoly F n) (t : F) :
    (f + g).eval t = f.eval t + g.eval t := by
  rw [LinePoly.eval, LinePoly.eval, LinePoly.eval, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    show (f i + g i) * t ^ (i : ℕ) = f i * t ^ (i : ℕ) + g i * t ^ (i : ℕ)
    ring

/-- A line in `F^m`, presented by a base point and a direction: `{base + t • direction}`. -/
abbrev Line := Point F m × Point F m

namespace Line

variable {F m}

/-- The canonical presentation of the line through `u` in direction `v`: if `v ≠ 0` and
`j` is its first nonzero coordinate, the direction is `v / v_j` and the base point is the
point of the line with vanishing `j`-th coordinate; if `v = 0`, the pair `(u, 0)`. -/
noncomputable def through (u v : Point F m) : Line F m :=
  if h : ∃ j, v j ≠ 0 then
    let j := Fin.find (fun j => v j ≠ 0) h
    (u - u j • ((v j)⁻¹ • v), (v j)⁻¹ • v)
  else (u, 0)

/-- Membership of a point in a line. -/
def Mem (ℓ : Line F m) (x : Point F m) : Prop := ∃ t : F, x = ℓ.1 + t • ℓ.2

instance (ℓ : Line F m) : DecidablePred ℓ.Mem := fun _ => by unfold Mem; infer_instance

/-- The parameter of a point of a canonically presented line: its coordinate at the first
nonzero coordinate of the direction (`0` for a singleton line). -/
noncomputable def param (ℓ : Line F m) (x : Point F m) : F :=
  if h : ∃ j, ℓ.2 j ≠ 0 then x (Fin.find (fun j => ℓ.2 j ≠ 0) h) else 0

end Line

/-- Questions: a point, an axis-parallel line, or a (diagonal) line. -/
inductive Question
  | point (u : Point F m)
  | axisLine (ℓ : Line F m)
  | diagLine (ℓ : Line F m)
  deriving DecidableEq, Fintype

/-- Answers: a field element, a polynomial of degree `≤ d`, or one of degree `≤ m·d`. -/
inductive Answer
  | value (a : F)
  | axisPoly (f : LinePoly F d)
  | diagPoly (f : LinePoly F (m * d))
  deriving DecidableEq, Fintype

/-- The verifier's random choices: the sub-test, whether the roles are swapped (the line
goes to player B), the point `u`, the direction index `i` or `j`, and for diagonal lines
the first `j + 1` coordinates of the direction (the others vanish). -/
inductive Sample
  | axis (swap : Bool) (u : Point F m) (i : Fin m)
  | selfConsistency (u : Point F m)
  | diag (swap : Bool) (u : Point F m) (j : Fin m) (v : Fin (j.val + 1) → F)
  deriving DecidableEq, Fintype

namespace Sample

variable {F m}

/-- The probability of a sample: each sub-test has probability `1/3`, and within a sub-test
the swap, the point, the direction index and the direction are uniform. -/
noncomputable def weight : Sample F m → ℝ
  | axis _ _ _ => 1 / (6 * m * Fintype.card (Point F m))
  | selfConsistency _ => 1 / (3 * Fintype.card (Point F m))
  | diag _ _ j _ => 1 / (6 * m * Fintype.card (Point F m) * (Fintype.card F : ℝ) ^ (j.val + 1))

omit [DecidableEq F] in
theorem weight_nonneg (s : Sample F m) : 0 ≤ s.weight := by
  cases s <;> simp only [weight] <;> positivity

/-- Samples as a disjoint union of products, for summing over them. -/
def equivSum : Sample F m ≃
    (Bool × Point F m × Fin m) ⊕ Point F m ⊕ (Bool × Point F m × Σ j : Fin m, Fin (j.val + 1) → F) where
  toFun
    | axis b u i => .inl (b, u, i)
    | selfConsistency u => .inr (.inl u)
    | diag b u j v => .inr (.inr (b, u, ⟨j, v⟩))
  invFun
    | .inl (b, u, i) => axis b u i
    | .inr (.inl u) => selfConsistency u
    | .inr (.inr (b, u, ⟨j, v⟩)) => diag b u j v
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨b, u, i⟩ | u | ⟨b, u, j, v⟩ <;> rfl

omit [DecidableEq F] in
/-- The total probability is one (for `m ≠ 0`). -/
theorem sum_weight [NeZero m] : ∑ s : Sample F m, s.weight = 1 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hQ : (Fintype.card (Point F m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← equivSum.symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, equivSum,
    Equiv.coe_fn_symm_mk, weight, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_mul]
  have hdiag : ∀ j : Fin m, ((Fintype.card F : ℝ) ^ (j.val + 1)) *
      (1 / (6 * m * (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (j.val + 1))) =
      1 / (6 * m * (Fintype.card F : ℝ) ^ m) := by
    intro j
    field_simp
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The direction with the given first `j + 1` coordinates and vanishing other coordinates. -/
def extend {j : Fin m} (v : Fin (j.val + 1) → F) : Point F m :=
  fun k => if h : k.val ≤ j.val then v ⟨k.val, Nat.lt_succ_of_le h⟩ else 0

/-- The question pair of a sample (first component to player A). -/
noncomputable def questions : Sample F m → Question F m × Question F m
  | axis swap u i =>
      let p := (Question.axisLine (Line.through u (Pi.single i 1)), Question.point u)
      if swap then p.swap else p
  | selfConsistency u => (.point u, .point u)
  | diag swap u _ v =>
      let p := (Question.diagLine (Line.through u (extend v)), Question.point u)
      if swap then p.swap else p

end Sample

/-- The decision predicate: a line answer `f` and a point answer `a` are accepted iff the
point lies on the line and `f` evaluated at the parameter of the point is `a`; two point
answers are accepted iff the points are equal and the answers agree. -/
noncomputable def accepts : Question F m → Question F m → Answer F m d → Answer F m d → Bool
  | .axisLine ℓ, .point x, .axisPoly f, .value a => decide (ℓ.Mem x ∧ f.eval (ℓ.param x) = a)
  | .point x, .axisLine ℓ, .value a, .axisPoly f => decide (ℓ.Mem x ∧ f.eval (ℓ.param x) = a)
  | .point x, .point y, .value a, .value b => decide (x = y ∧ a = b)
  | .diagLine ℓ, .point x, .diagPoly f, .value a => decide (ℓ.Mem x ∧ f.eval (ℓ.param x) = a)
  | .point x, .diagLine ℓ, .value a, .diagPoly f => decide (ℓ.Mem x ∧ f.eval (ℓ.param x) = a)
  | _, _, _, _ => false

/-- The `(m, q, d)`-low individual degree test as a game, `q = Fintype.card F`, `m ≠ 0`. -/
noncomputable def lidtGame [NeZero m] :
    Game (Question F m) (Question F m) (Answer F m d) (Answer F m d) where
  μ x y := ∑ s : Sample F m, s.weight * if s.questions = (x, y) then 1 else 0
  μ_nonneg _ _ := Finset.sum_nonneg fun s _ =>
    mul_nonneg s.weight_nonneg (by split_ifs <;> norm_num)
  μ_sum_one := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    simp only [← Finset.mul_sum, Prod.mk.eta, Fintype.sum_ite_eq, mul_one]
    exact Sample.sum_weight
  D := accepts F m d

/-! ## Vocabulary for the soundness theorem -/

variable {F m d} [NeZero m]

/-- Polynomials in `m` variables of individual degree at most `d`, given by their
coefficients on the monomials `∏ᵢ Xᵢ^(eᵢ)` with all `eᵢ ≤ d`. -/
abbrev LowIndDegPoly := (Fin m → Fin (d + 1)) → F

/-- Evaluation at a point of `F^m`. -/
def LowIndDegPoly.eval (p : LowIndDegPoly (F := F) (m := m) (d := d)) (u : Point F m) : F :=
  ∑ e, p e * ∏ i, u i ^ (e i : ℕ)

/-- The field element answered to a point question; ill-typed answers are read as `0`
(they are rejected by the test, so this only helps the strategy). -/
def Answer.toValue : Answer F m d → F
  | .value a => a
  | _ => 0

/-- The point measurements of player A in a strategy for the test, as POVMs with outcomes
in `F`. -/
noncomputable def pointPOVMA (S : TensorProductStrategy (lidtGame F m d)) (u : Point F m) :
    POVM F (Fin S.dA) :=
  (S.PA.toPOVM (.point u)).map Answer.toValue

/-- The point measurements of player B in a strategy for the test, as POVMs with outcomes
in `F`. -/
noncomputable def pointPOVMB (S : TensorProductStrategy (lidtGame F m d)) (u : Point F m) :
    POVM F (Fin S.dB) :=
  (S.PB.toPOVM (.point u)).map Answer.toValue

/-- Evaluation at `u` of a measurement `G` with polynomial outcomes: the POVM with outcomes
in `F` whose operator for `a` is the sum of the operators of the polynomials `p` with
`p(u) = a`. -/
noncomputable def evalPOVM {n : Type*} [Fintype n] [DecidableEq n]
    (G : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d)) (Matrix n n ℂ))
    (u : Point F m) : POVM F n :=
  (G.toPOVM ()).map fun p => p.eval u

/-- The error bound of the soundness theorem, as proved in the MIPStarRE development:
`100000 · k² · m⁴ · (ε^(1/40000) + (d/q)^(1/40000) + exp(−k / (2560000 m²)))`. -/
noncomputable def lidtError (m d q k : ℕ) (ε : ℝ) : ℝ :=
  100000 * (k : ℝ) ^ 2 * (m : ℝ) ^ 4 *
    (ε ^ (1 / 40000 : ℝ) + ((d : ℝ) / q) ^ (1 / 40000 : ℝ) +
      Real.exp (-(k : ℝ) / (2560000 * (m : ℝ) ^ 2)))

end MIPRE.LIDT

end

/- MIPRE.Background.LIDT.Adapter.Reparam -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The seeded-CL adapter, part 2: affine reparametrization of a line answer

Both tests answer a line question with a univariate polynomial in *the parameter of the line*,
and they parametrize the same line differently: the base points differ by a multiple of the
direction and the directions differ by a scalar (see
`MIPRE.Background.LIDT.Adapter.Geometry`, and the correction in
`planning/lidt-cl-adapter.md`). So converting an answer means substituting an affine map
`t ↦ a t + b` into the polynomial — the "canonicalization and rebasing" of
`rem:lidt-cl-adapter`.

Answers are coefficient vectors (`LinePoly F k = Fin (k+1) → F`), and the substitution has to
preserve the degree bound exactly, since the bound *is* the answer alphabet: an adapter that
raised the degree would not be producing an answer of the canonical-line test at all.

Doing this directly on coefficient vectors means a Taylor shift, hence the binomial theorem by
hand. Going through `Polynomial F` avoids that entirely: `toPoly` and `ofPoly` are mutually
inverse between coefficient vectors and polynomials of degree at most `k`
(`ofPoly_toPoly`, `toPoly_ofPoly`), `natDegree_comp_le` gives the degree bound for free, and
the inverse substitution is the composition with the inverse affine map, so the
reparametrization is a bijection with no computation on coefficients at all.
-/

namespace MIPRE.LIDT.Adapter

open Finset Polynomial

variable {F : Type*} [Field F] {k : ℕ}

/-! ## Coefficient vectors and polynomials -/

/-- A coefficient vector, as a polynomial. -/
noncomputable def toPoly (f : LinePoly F k) : F[X] :=
  ∑ i, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)

/-- A polynomial's coefficients, truncated to degree `k`. -/
def ofPoly (p : F[X]) : LinePoly F k := fun i => p.coeff (i : ℕ)

@[simp] theorem ofPoly_apply (p : F[X]) (i : Fin (k + 1)) :
    (ofPoly p : LinePoly F k) i = p.coeff (i : ℕ) := rfl

theorem natDegree_toPoly_le (f : LinePoly F k) : (toPoly f).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).natDegree
      ≤ (i : ℕ) := by
        simpa using natDegree_C_mul_le (f i) (Polynomial.X ^ (i : ℕ))
    _ ≤ k := Nat.lt_succ_iff.mp i.isLt

@[simp] theorem coeff_toPoly (f : LinePoly F k) (i : Fin (k + 1)) :
    (toPoly f).coeff (i : ℕ) = f i := by
  rw [toPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp
  · rw [coeff_C_mul, coeff_X_pow, if_neg (fun hc => hj (Fin.ext hc.symm)), mul_zero]

@[simp] theorem ofPoly_toPoly (f : LinePoly F k) : (ofPoly (toPoly f) : LinePoly F k) = f := by
  funext i
  exact coeff_toPoly f i

/-- Evaluation agrees with `Polynomial.eval`. -/
theorem eval_toPoly (f : LinePoly F k) (t : F) : (toPoly f).eval t = f.eval t := by
  rw [toPoly, eval_finsetSum, LinePoly.eval]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- On polynomials of degree at most `k`, truncation loses nothing. -/
theorem toPoly_ofPoly {p : F[X]} (hp : p.natDegree ≤ k) :
    toPoly (ofPoly p : LinePoly F k) = p := by
  ext j
  by_cases hj : j ≤ k
  · have h := coeff_toPoly (ofPoly p : LinePoly F k) ⟨j, Nat.lt_succ_of_le hj⟩
    simpa using h
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)),
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_toPoly_le (ofPoly p : LinePoly F k)) (by omega))]

/-- Evaluating the truncation of a polynomial of degree at most `k`. -/
theorem eval_ofPoly {p : F[X]} (hp : p.natDegree ≤ k) (t : F) :
    (ofPoly p : LinePoly F k).eval t = p.eval t := by
  rw [← eval_toPoly, toPoly_ofPoly hp]

/-! ## The affine substitution -/

/-- The affine map to substitute. -/
noncomputable def affineMap (a b : F) : F[X] := Polynomial.C a * Polynomial.X + Polynomial.C b

theorem natDegree_affineMap_le (a b : F) : (affineMap a b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simpa using natDegree_C_mul_le a Polynomial.X
  · simp

@[simp] theorem eval_affineMap (a b t : F) : (affineMap a b).eval t = a * t + b := by
  simp [affineMap]

/-- **Affine reparametrization of an answer**: `reparam a b f` is the coefficient vector of
`t ↦ f (a t + b)`, of the same degree bound. -/
noncomputable def reparam (a b : F) (f : LinePoly F k) : LinePoly F k :=
  ofPoly ((toPoly f).comp (affineMap a b))

theorem natDegree_comp_affineMap_le (a b : F) (f : LinePoly F k) :
    ((toPoly f).comp (affineMap a b)).natDegree ≤ k :=
  (natDegree_comp_le).trans (by
    calc (toPoly f).natDegree * (affineMap a b).natDegree
        ≤ (toPoly f).natDegree * 1 :=
          Nat.mul_le_mul_left _ (natDegree_affineMap_le a b)
      _ ≤ k := by rw [mul_one]; exact natDegree_toPoly_le f)

@[simp] theorem eval_reparam (a b : F) (f : LinePoly F k) (t : F) :
    (reparam a b f).eval t = f.eval (a * t + b) := by
  rw [reparam, eval_ofPoly (natDegree_comp_affineMap_le a b f), eval_comp, eval_affineMap,
    eval_toPoly]

end MIPRE.LIDT.Adapter

end

/- MIPRE.Background.LIDT.Coefficients -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Coefficient vectors of low-individual-degree polynomials

`LowIndDegPoly F n d` is a coefficient vector indexed by exponent vectors with entries at most `d`.
This file is the algebra of those vectors that more than one analysis needs, moved here from the
Pauli basis test's `Dummy.lean` and `Linear.lean` (where it was first written) so that the
simultaneous low-degree test, which sits below the Pauli test in the import graph, can use it.
The names are unchanged.

* **Schwartz--Zippel for any finite variable type** (`prob_agreeOn_le_individualDegree`), and the
  bridge `LowIndDegPoly.toMv` to `MvPolynomial` with its evaluation, coefficient and
  individual-degree facts; `card_eval_eq_zero_le` is the form a nonzero coefficient vector needs.
* **Coefficients of a monomial pattern.** `LowIndDegPoly.coef g T t` is the coefficient vector, in
  the variables outside `T`, of the monomial `∏_{k ∈ T} u_k^{t k}`, and `eval_eq_sum_coef` is the
  decomposition `g(u) = ∑_t u^t_T · (coef g T t)(u)`.
-/

noncomputable section

/-! ## Schwartz--Zippel for any finite variable type -/

namespace MIPRE.LowDegree

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The points of `F^σ` at which two polynomials agree. -/
def agreeOn (f g : MvPolynomial σ F) : Finset (σ → F) := {x ∈ univ | eval x f = eval x g}

@[simp] theorem mem_agreeOn {f g : MvPolynomial σ F} {x : σ → F} :
    x ∈ agreeOn f g ↔ eval x f = eval x g := by
  simp [agreeOn]

/-- **Schwartz--Zippel, individual-degree form, for any finite variable type**: two unequal
polynomials of individual degree at most `d` in the variables `σ` agree at a uniformly random
point of `F^σ` with probability at most `|σ| d / q`. -/
theorem prob_agreeOn_le_individualDegree {f g : MvPolynomial σ F} (hfg : f ≠ g) {d : ℕ}
    (hf : ∀ i, f.degreeOf i ≤ d) (hg : ∀ i, g.degreeOf i ≤ d) :
    ((agreeOn f g).card : ℝ) / (Fintype.card F : ℝ) ^ Fintype.card σ
      ≤ (Fintype.card σ : ℝ) * d / Fintype.card F := by
  set e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hne : rename e f ≠ rename e g := fun h => hfg (rename_injective e e.injective h)
  have hdeg : ∀ p : MvPolynomial σ F, (∀ i, p.degreeOf i ≤ d) →
      ∀ j, (rename e p).degreeOf j ≤ d := fun p hp j => by
    have := degreeOf_rename_of_injective (p := p) e.injective (e.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    exact hp _
  have h := prob_agree_le_individualDegree hne (hdeg f hf) (hdeg g hg)
  have hcard : (agreeOn f g).card = (agree (rename e f) (rename e g)).card := by
    refine Finset.card_equiv (Equiv.arrowCongr e (Equiv.refl F)) fun x => ?_
    rw [mem_agreeOn, mem_agree, eval_rename, eval_rename]
    have hx : ((Equiv.arrowCongr e (Equiv.refl F)) x) ∘ e = x := by
      funext i
      simp [Equiv.arrowCongr_apply]
    rw [hx]
  rw [hcard]
  exact h

end MIPRE.LowDegree

/-! ## Coefficient vectors as polynomials -/

namespace MIPRE.LIDT

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

/-- An exponent vector with entries at most `d`, as a finitely supported function. -/
def expFinsupp (e : Fin n → Fin (d + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

@[simp] theorem expFinsupp_apply (e : Fin n → Fin (d + 1)) (i : Fin n) :
    expFinsupp e i = (e i : ℕ) := rfl

theorem expFinsupp_injective : Function.Injective (expFinsupp (n := n) (d := d)) :=
  fun _ _ h => funext fun i => Fin.ext (congrArg (fun v : Fin n →₀ ℕ => v i) h)

/-- **The polynomial a coefficient vector denotes.** -/
def LowIndDegPoly.toMv (g : LowIndDegPoly (F := F) (m := n) (d := d)) : MvPolynomial (Fin n) F :=
  ∑ e, monomial (expFinsupp e) (g e)

omit [Fintype F] [DecidableEq F] in
theorem LowIndDegPoly.eval_toMv (g : LowIndDegPoly (F := F) (m := n) (d := d)) (u : Point F n) :
    MvPolynomial.eval u g.toMv = g.eval u := by
  simp only [LowIndDegPoly.toMv, map_sum, MvPolynomial.eval_monomial, LowIndDegPoly.eval]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem LowIndDegPoly.coeff_toMv (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (e : Fin n → Fin (d + 1)) : g.toMv.coeff (expFinsupp e) = g e := by
  simp only [LowIndDegPoly.toMv, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e (fun e' _ hne => if_neg (expFinsupp_injective.ne hne))
    (fun h => absurd (mem_univ e) h)]
  exact if_pos rfl

omit [Fintype F] [DecidableEq F] in
theorem LowIndDegPoly.degreeOf_toMv_le (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (i : Fin n) : g.toMv.degreeOf i ≤ d := by
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff, LowIndDegPoly.toMv, coeff_sum] at hs
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [coeff_monomial] at he
  split_ifs at he with h
  · rw [← h, expFinsupp_apply]
    exact Nat.lt_succ_iff.mp (e i).isLt
  · exact absurd rfl he

omit [Fintype F] [DecidableEq F] in
/-- Renaming along an injection keeps individual degrees bounded, at every target variable. -/
theorem degreeOf_rename_le {σ τ : Type*} {p : MvPolynomial σ F} {f : σ → τ}
    (hf : Function.Injective f) {d : ℕ} (hp : ∀ i, p.degreeOf i ≤ d) (j : τ) :
    (rename f p).degreeOf j ≤ d := by
  rw [degreeOf_le_iff]
  intro s hs
  obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero f p s (mem_support_iff.mp hs)
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    rw [Finsupp.mapDomain_apply hf]
    exact degreeOf_le_iff.mp (hp i) v (mem_support_iff.mpr hv)
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
    exact Nat.zero_le _

end MIPRE.LIDT

/-! ## Coefficients of a monomial pattern -/

namespace MIPRE.LIDT

open Finset

variable {F : Type*} [Field F] {n d : ℕ}

/-- Evaluation of coefficient vectors is additive: `(p - q)(u) = p(u) - q(u)`. -/
theorem LowIndDegPoly.eval_sub (p q : LowIndDegPoly (F := F) (m := n) (d := d)) (u : Point F n) :
    (p - q).eval u = p.eval u - q.eval u := by
  simp only [LowIndDegPoly.eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The exponent vector `e` with its coordinates in `T` replaced by those of the pattern `t`. -/
def patch (T : Finset (Fin n)) (t e : Fin n → Fin (d + 1)) : Fin n → Fin (d + 1) :=
  fun k => if k ∈ T then t k else e k

/-- The part of an exponent vector on `T`. -/
def maskOn (T : Finset (Fin n)) (e : Fin n → Fin (d + 1)) : Fin n → Fin (d + 1) :=
  fun k => if k ∈ T then e k else 0

/-- The part of an exponent vector off `T`. -/
def maskOff (T : Finset (Fin n)) (e : Fin n → Fin (d + 1)) : Fin n → Fin (d + 1) :=
  fun k => if k ∈ T then 0 else e k

theorem patch_maskOn_maskOff (T : Finset (Fin n)) (e : Fin n → Fin (d + 1)) :
    patch T (maskOn T e) (maskOff T e) = e := by
  funext k
  simp only [patch, maskOn, maskOff]
  split_ifs <;> rfl

theorem maskOn_patch (T : Finset (Fin n)) (t e : Fin n → Fin (d + 1)) :
    maskOn T (patch T t e) = maskOn T t := by
  funext k
  simp only [maskOn, patch]
  split_ifs <;> rfl

theorem maskOff_patch (T : Finset (Fin n)) (t e : Fin n → Fin (d + 1)) :
    maskOff T (patch T t e) = maskOff T e := by
  funext k
  simp only [maskOff, patch]
  split_ifs <;> rfl

theorem maskOn_eq_self {T : Finset (Fin n)} {t : Fin n → Fin (d + 1)} (h : ∀ k ∉ T, t k = 0) :
    maskOn T t = t := by
  funext k
  simp only [maskOn]
  split_ifs with hk
  · rfl
  · exact (h k hk).symm

theorem maskOff_eq_self {T : Finset (Fin n)} {e : Fin n → Fin (d + 1)} (h : ∀ k ∈ T, e k = 0) :
    maskOff T e = e := by
  funext k
  simp only [maskOff]
  split_ifs with hk
  · exact (h k hk).symm
  · rfl

theorem maskOn_apply_of_not {T : Finset (Fin n)} (e : Fin n → Fin (d + 1)) {k : Fin n}
    (hk : k ∉ T) : maskOn T e k = 0 := if_neg hk

theorem maskOff_apply_of {T : Finset (Fin n)} (e : Fin n → Fin (d + 1)) {k : Fin n}
    (hk : k ∈ T) : maskOff T e k = 0 := if_pos hk

/-- **The coefficient of a monomial pattern**: the coefficient vector, in the variables outside
`T`, of the monomial `∏_{k ∈ T} u_k^{t k}` in `g`; zero unless the pattern is supported in `T`. -/
def LowIndDegPoly.coef (g : LowIndDegPoly (F := F) (m := n) (d := d)) (T : Finset (Fin n))
    (t : Fin n → Fin (d + 1)) : LowIndDegPoly (F := F) (m := n) (d := d) :=
  fun e => if (∀ k ∈ T, e k = 0) ∧ (∀ k ∉ T, t k = 0) then g (patch T t e) else 0

/-- The product of powers splits along `T`. -/
theorem prod_pow_patch (T : Finset (Fin n)) (u : Point F n) {t e : Fin n → Fin (d + 1)}
    (he : ∀ k ∈ T, e k = 0) :
    (∏ k ∈ T, u k ^ (t k : ℕ)) * ∏ k, u k ^ (e k : ℕ)
      = ∏ k, u k ^ ((patch T t e k : Fin (d + 1)) : ℕ) := by
  classical
  have h1 : ∏ k, u k ^ (e k : ℕ) = ∏ k ∈ univ.filter (fun k => k ∉ T), u k ^ (e k : ℕ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k => k ∈ T)]
    rw [Finset.prod_eq_one fun k hk => by rw [he k (Finset.mem_filter.mp hk).2]; simp, one_mul]
  have h2 : ∏ k, u k ^ ((patch T t e k : Fin (d + 1)) : ℕ)
      = (∏ k ∈ univ.filter (fun k => k ∈ T), u k ^ (t k : ℕ))
        * ∏ k ∈ univ.filter (fun k => k ∉ T), u k ^ (e k : ℕ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k => k ∈ T)]
    congr 1
    · exact Finset.prod_congr rfl fun k hk => by rw [patch, if_pos (Finset.mem_filter.mp hk).2]
    · exact Finset.prod_congr rfl fun k hk => by rw [patch, if_neg (Finset.mem_filter.mp hk).2]
  have hT : univ.filter (fun k : Fin n => k ∈ T) = T := by
    ext k
    simp
  rw [h1, h2, hT]

/-- **Decomposition along the patterns on `T`**: `g(u) = ∑_t u^t_T · (coef g T t)(u)`. -/
theorem LowIndDegPoly.eval_eq_sum_coef (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (T : Finset (Fin n)) (u : Point F n) :
    g.eval u = ∑ t : Fin n → Fin (d + 1), (∏ k ∈ T, u k ^ (t k : ℕ)) * (g.coef T t).eval u := by
  classical
  simp only [LowIndDegPoly.eval, LowIndDegPoly.coef, Finset.mul_sum]
  -- both sides as sums over pairs `(t, e)`
  have hterm : ∀ (t e : Fin n → Fin (d + 1)),
      (∏ k ∈ T, u k ^ (t k : ℕ))
          * ((if (∀ k ∈ T, e k = 0) ∧ (∀ k ∉ T, t k = 0) then g (patch T t e) else 0)
            * ∏ k, u k ^ (e k : ℕ))
        = if (∀ k ∈ T, e k = 0) ∧ (∀ k ∉ T, t k = 0) then
            g (patch T t e) * ∏ k, u k ^ ((patch T t e k : Fin (d + 1)) : ℕ) else 0 := by
    intro t e
    split_ifs with h
    · rw [← prod_pow_patch T u h.1]
      ring
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => patch T p.1 p.2) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro p₁ _ h₁ p₂ _ h₂ heq
    have hC₁ : (∀ k ∈ T, p₁.2 k = 0) ∧ (∀ k ∉ T, p₁.1 k = 0) := by
      by_contra hc
      exact h₁ (if_neg hc)
    have hC₂ : (∀ k ∈ T, p₂.2 k = 0) ∧ (∀ k ∉ T, p₂.1 k = 0) := by
      by_contra hc
      exact h₂ (if_neg hc)
    have hon := congrArg (maskOn T) heq
    have hoff := congrArg (maskOff T) heq
    rw [maskOn_patch, maskOn_patch, maskOn_eq_self hC₁.2, maskOn_eq_self hC₂.2] at hon
    rw [maskOff_patch, maskOff_patch, maskOff_eq_self hC₁.1, maskOff_eq_self hC₂.1] at hoff
    exact Prod.ext hon hoff
  · intro e _ he
    have hC : (∀ k ∈ T, maskOff T e k = 0) ∧ (∀ k ∉ T, maskOn T e k = 0) :=
      ⟨fun k hk => maskOff_apply_of e hk, fun k hk => maskOn_apply_of_not e hk⟩
    refine ⟨(maskOn T e, maskOff T e), Finset.mem_univ _, ?_, patch_maskOn_maskOff T e⟩
    rw [if_pos hC, patch_maskOn_maskOff]
    exact he
  · intro p _ hp
    have hC : (∀ k ∈ T, p.2 k = 0) ∧ (∀ k ∉ T, p.1 k = 0) := by
      by_contra hc
      exact hp (if_neg hc)
    rw [if_pos hC]

/-- A coefficient vector on `T` reads no coordinate in `T`. -/
theorem LowIndDegPoly.eval_coef_of_eq_off (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (T : Finset (Fin n)) (t : Fin n → Fin (d + 1)) {u u' : Point F n}
    (h : ∀ k ∉ T, u k = u' k) : (g.coef T t).eval u = (g.coef T t).eval u' := by
  classical
  simp only [LowIndDegPoly.eval, LowIndDegPoly.coef]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with he
  · congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ T
    · rw [he.1 k hk]
      simp
    · rw [h k hk]
  · simp

/-- A coefficient vector is nonzero where the polynomial has a nonzero coefficient with the
pattern. -/
theorem LowIndDegPoly.coef_maskOff (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (T : Finset (Fin n)) (e : Fin n → Fin (d + 1)) :
    g.coef T (maskOn T e) (maskOff T e) = g e := by
  rw [LowIndDegPoly.coef, if_pos ⟨fun k hk => maskOff_apply_of e hk,
    fun k hk => maskOn_apply_of_not e hk⟩, patch_maskOn_maskOff]

/-- **Schwartz--Zippel for a nonzero coefficient vector**: it vanishes at a uniform point with
probability at most `n d / q`. -/
theorem card_eval_eq_zero_le [Fintype F] [DecidableEq F]
    {G : LowIndDegPoly (F := F) (m := n) (d := d)} (hG : G ≠ 0) :
    ((univ.filter fun u : Point F n => G.eval u = 0).card : ℝ) / (Fintype.card F : ℝ) ^ n
      ≤ (n : ℝ) * d / Fintype.card F := by
  classical
  have hne : G.toMv ≠ 0 := by
    intro h
    apply hG
    funext e
    have := LowIndDegPoly.coeff_toMv G e
    rw [h, MvPolynomial.coeff_zero] at this
    exact this.symm
  have h := LowDegree.prob_agree_le_individualDegree hne (d := d) (LowIndDegPoly.degreeOf_toMv_le G)
    (fun i => by rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _)
  have hcard : LowDegree.agree G.toMv 0 = univ.filter fun u : Point F n => G.eval u = 0 := by
    ext u
    simp [LowDegree.mem_agree, LowIndDegPoly.eval_toMv]
  rw [hcard] at h
  exact h

end MIPRE.LIDT

end

end


