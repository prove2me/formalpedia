-- Prove2me | Definitions.hex_69.hex_6a.Def_NCTBatch034
-- name    : NCTBatch034
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:06:54.743309+00:00
-- url     : https://prove2.me/theorems/696aefc6-8ff2-5d54-9ae5-01cf85d1e70e
-- title:
--   Closeness estimates and generalized Pauli observables
-- statement:
--   The Hilbert–Schmidt distance controls changes of observables in a finite-dimensional strategy. Weyl relations describe generalized Pauli observables over a field of characteristic two. A perfect strategy rejects no question pair in the support.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/PerfectStrategy.lean
--   Companion modules in the same revision include MIPRE.Foundations.Closeness, MIPRE.Foundations.Weyl.

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.Closeness -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The Hilbert--Schmidt closeness calculus

Every soundness argument in the pipeline compares two families of operators in the
*state-dependent* distance `∑_a ‖(M_a - N_a)|ψ⟩‖²` and then passes from closeness of the
families to closeness of the values, losing a square root. For a *synchronous* strategy the
state is the normalized trace itself, so that distance is the normalized Hilbert--Schmidt
distance of `MIPRE/Foundations/Distances.lean`, and the whole calculus follows from
Cauchy--Schwarz for `MIPRE.hsInner`.

This file is that calculus, and nothing about games.

* `MIPRE.ntr` — the real part of the normalized trace `Tr(M)/d`, with the identities the
  arguments use: additive, tracial (`ntr_mul_comm`), `ntr 1 = 1`;
* `hsNormSq_add`, `hsNormSq_sub` — the parallelogram expansion, which is where the cross term
  `2⟨A, B⟩` that Cauchy--Schwarz then bounds comes from;
* `re_hsInner_le`, `abs_re_hsInner_le` — **Cauchy--Schwarz** for the normalized
  Hilbert--Schmidt inner product;
* `sum_abs_re_hsInner_le` — Cauchy--Schwarz once more, over a finite index set: the form the
  arguments actually use, with the two sums of squared norms on the right;
* `sum_mul_sqrt_le` — the averaging step `𝔼 √f ≤ √(𝔼 f)`, again Cauchy--Schwarz.

## Implementation notes

`hsInner A B = τ(Aᴴ B)` is the inner product of a genuine inner product space (Mathlib's
`Matrix.toMatrixInnerProductSpace` at the identity), but that structure is a
`noncomputable def` rather than an instance, so using it would mean carrying `letI` through
every statement. Cauchy--Schwarz is instead proved here from the entrywise formula and
`Real.sum_sqrt_mul_sqrt_le`, which is the same proof and costs one lemma.
-/

namespace MIPRE

open Finset ComplexOrder Matrix

variable {n : Type*} [Fintype n]

/-! ## The normalized trace as a real number -/

/-- The real part of the dimension-normalized trace, `τ(M) = Tr(M)/d`. Outcome probabilities
of a synchronous strategy are values of this, and so is every quantity the closeness calculus
manipulates. -/
noncomputable def ntr (M : Matrix n n ℂ) : ℝ := M.trace.re / (Fintype.card n : ℝ)

@[simp] theorem ntr_zero : ntr (0 : Matrix n n ℂ) = 0 := by simp [ntr]

theorem ntr_fin (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : ntr M = M.trace.re / (d : ℝ) := by
  rw [ntr, Fintype.card_fin]

theorem ntr_add (A B : Matrix n n ℂ) : ntr (A + B) = ntr A + ntr B := by
  simp [ntr, Matrix.trace_add, add_div]

theorem ntr_sub (A B : Matrix n n ℂ) : ntr (A - B) = ntr A - ntr B := by
  simp [ntr, Matrix.trace_sub, sub_div]

theorem ntr_neg (A : Matrix n n ℂ) : ntr (-A) = -ntr A := by
  simp [ntr, Matrix.trace_neg, neg_div]

theorem ntr_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    ntr (∑ i ∈ s, f i) = ∑ i ∈ s, ntr (f i) := by
  simp [ntr, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]

theorem ntr_mul_comm (A B : Matrix n n ℂ) : ntr (A * B) = ntr (B * A) := by
  rw [ntr, ntr, Matrix.trace_mul_comm]

theorem ntr_conjTranspose (A : Matrix n n ℂ) : ntr Aᴴ = ntr A := by
  rw [ntr, ntr, Matrix.trace_conjTranspose]
  simp

theorem ntr_one [DecidableEq n] [Nonempty n] : ntr (1 : Matrix n n ℂ) = 1 := by
  have h : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [ntr, Matrix.trace_one]
  simp

/-! ## The Hilbert--Schmidt inner product, in terms of `ntr` -/

theorem re_hsInner_eq (A B : Matrix n n ℂ) : (hsInner A B).re = ntr (Aᴴ * B) := by
  rw [hsInner, ntr, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

theorem hsNormSq_eq (A : Matrix n n ℂ) : hsNormSq A = ntr (Aᴴ * A) := by
  rw [hsNormSq, re_hsInner_eq]

theorem re_hsInner_comm (A B : Matrix n n ℂ) : (hsInner B A).re = (hsInner A B).re := by
  rw [re_hsInner_eq, re_hsInner_eq, ← ntr_conjTranspose (Bᴴ * A), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem hsNormSq_neg (A : Matrix n n ℂ) : hsNormSq (-A) = hsNormSq A := by
  rw [hsNormSq_eq, hsNormSq_eq, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg]

theorem re_hsInner_neg_right (A B : Matrix n n ℂ) :
    (hsInner A (-B)).re = -(hsInner A B).re := by
  rw [re_hsInner_eq, re_hsInner_eq, Matrix.mul_neg, ntr_neg]

theorem re_hsInner_neg_left (A B : Matrix n n ℂ) :
    (hsInner (-A) B).re = -(hsInner A B).re := by
  rw [← re_hsInner_comm (-A) B, re_hsInner_neg_right B A, re_hsInner_comm A B]

theorem re_hsInner_sub_left (A B C : Matrix n n ℂ) :
    (hsInner (A - B) C).re = (hsInner A C).re - (hsInner B C).re := by
  rw [re_hsInner_eq, re_hsInner_eq, re_hsInner_eq, Matrix.conjTranspose_sub, Matrix.sub_mul,
    ntr_sub]

theorem re_hsInner_sub_right (A B C : Matrix n n ℂ) :
    (hsInner A (B - C)).re = (hsInner A B).re - (hsInner A C).re := by
  rw [re_hsInner_eq, re_hsInner_eq, re_hsInner_eq, Matrix.mul_sub, ntr_sub]

theorem hsNormSq_eq_re_hsInner_self (A : Matrix n n ℂ) : hsNormSq A = (hsInner A A).re := rfl

/-- The parallelogram expansion: the cross term is what Cauchy--Schwarz then bounds. -/
theorem hsNormSq_add (A B : Matrix n n ℂ) :
    hsNormSq (A + B) = hsNormSq A + 2 * (hsInner A B).re + hsNormSq B := by
  rw [hsNormSq_eq, hsNormSq_eq, hsNormSq_eq, re_hsInner_eq, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ntr_add, ntr_add, ntr_add]
  have h : ntr (Bᴴ * A) = ntr (Aᴴ * B) := by
    rw [← re_hsInner_eq, ← re_hsInner_eq, re_hsInner_comm]
  rw [h]
  ring

theorem hsNormSq_sub (A B : Matrix n n ℂ) :
    hsNormSq (A - B) = hsNormSq A - 2 * (hsInner A B).re + hsNormSq B := by
  rw [sub_eq_add_neg, hsNormSq_add, hsNormSq_neg, re_hsInner_neg_right]
  ring

/-! ## Cauchy--Schwarz -/

/-- The trace of `Aᴴ B`, entrywise. -/
theorem trace_conjTranspose_mul_eq (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace = ∑ p : n × n, star (A p.1 p.2) * B p.1 p.2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type_right]

theorem re_trace_self_eq (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ∑ p : n × n, ‖A p.1 p.2‖ ^ 2 := by
  rw [trace_conjTranspose_mul_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
  ring

theorem re_trace_self_nonneg (A : Matrix n n ℂ) : 0 ≤ (Aᴴ * A).trace.re := by
  rw [re_trace_self_eq]
  positivity

theorem re_trace_mul_le (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace.re ≤ √((Aᴴ * A).trace.re) * √((Bᴴ * B).trace.re) := by
  calc (Aᴴ * B).trace.re
      ≤ ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
        rw [trace_conjTranspose_mul_eq, Complex.re_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        calc (star (A p.1 p.2) * B p.1 p.2).re
            ≤ ‖star (A p.1 p.2) * B p.1 p.2‖ := Complex.re_le_norm _
          _ = ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by rw [norm_mul, norm_star]
    _ = ∑ p : n × n, √(‖A p.1 p.2‖ ^ 2) * √(‖B p.1 p.2‖ ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(∑ p : n × n, ‖A p.1 p.2‖ ^ 2) * √(∑ p : n × n, ‖B p.1 p.2‖ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun _ => by positivity) (fun _ => by positivity)
    _ = √((Aᴴ * A).trace.re) * √((Bᴴ * B).trace.re) := by
        rw [re_trace_self_eq, re_trace_self_eq]

/-- **Cauchy--Schwarz** for the normalized Hilbert--Schmidt inner product. -/
theorem re_hsInner_le (A B : Matrix n n ℂ) :
    (hsInner A B).re ≤ √(hsNormSq A) * √(hsNormSq B) := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hc | hc
  · have hn : IsEmpty n := Fintype.card_eq_zero_iff.mp hc
    simp [hsInner, hsNormSq]
  · have hd : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast hc
    have e1 : (hsInner A B).re = (Aᴴ * B).trace.re / (Fintype.card n : ℝ) := by
      rw [re_hsInner_eq, ntr]
    have e2 : √(hsNormSq A) * √(hsNormSq B)
        = √((Aᴴ * A).trace.re) * √((Bᴴ * B).trace.re) / (Fintype.card n : ℝ) := by
      rw [hsNormSq_eq, hsNormSq_eq, ntr, ntr, Real.sqrt_div (re_trace_self_nonneg A),
        Real.sqrt_div (re_trace_self_nonneg B), div_mul_div_comm, Real.mul_self_sqrt hd.le]
    rw [e1, e2]
    gcongr
    exact re_trace_mul_le A B

/-- Cauchy--Schwarz, both signs. -/
theorem abs_re_hsInner_le (A B : Matrix n n ℂ) :
    |(hsInner A B).re| ≤ √(hsNormSq A) * √(hsNormSq B) := by
  refine abs_le.mpr ⟨?_, re_hsInner_le A B⟩
  have h := re_hsInner_le (-A) B
  rw [hsNormSq_neg, re_hsInner_neg_left] at h
  linarith

/-- **Cauchy--Schwarz over a finite index set**, the form the soundness arguments use. -/
theorem sum_abs_re_hsInner_le {ι : Type*} (s : Finset ι) (M N : ι → Matrix n n ℂ) :
    |∑ i ∈ s, (hsInner (M i) (N i)).re|
      ≤ √(∑ i ∈ s, hsNormSq (M i)) * √(∑ i ∈ s, hsNormSq (N i)) := by
  calc |∑ i ∈ s, (hsInner (M i) (N i)).re|
      ≤ ∑ i ∈ s, |(hsInner (M i) (N i)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, √(hsNormSq (M i)) * √(hsNormSq (N i)) :=
        Finset.sum_le_sum fun i _ => abs_re_hsInner_le _ _
    _ ≤ √(∑ i ∈ s, hsNormSq (M i)) * √(∑ i ∈ s, hsNormSq (N i)) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun i => hsNormSq_nonneg (M i))
          (fun i => hsNormSq_nonneg (N i))

/-! ## Projections

A *projection* here is what a projective measurement's operators are: self-adjoint and
idempotent. Under the normalized trace the squared Hilbert--Schmidt norm of a projection, and
of a product of two projections, collapses to a normalized trace, which is what turns the
closeness calculus into statements about outcome probabilities. -/

/-- A projection's squared Hilbert--Schmidt norm is its normalized trace. -/
theorem hsNormSq_of_proj {P : Matrix n n ℂ} (hsa : star P = P) (hid : P * P = P) :
    hsNormSq P = ntr P := by
  rw [hsNormSq_eq, ← Matrix.star_eq_conjTranspose, hsa, hid]

/-- The squared Hilbert--Schmidt norm of a product of two projections is the normalized trace
of the product -- the very quantity a synchronous strategy's value is built from. -/
theorem hsNormSq_mul_of_proj {P Q : Matrix n n ℂ} (hP : star P = P) (hPid : P * P = P)
    (hQ : star Q = Q) (hQid : Q * Q = Q) : hsNormSq (P * Q) = ntr (P * Q) := by
  rw [hsNormSq_eq, ← Matrix.star_eq_conjTranspose, star_mul, hP, hQ,
    show Q * P * (P * Q) = Q * (P * P) * Q from by noncomm_ring, hPid, ntr_mul_comm,
    show Q * (Q * P) = Q * Q * P from by noncomm_ring, hQid]
  exact ntr_mul_comm Q P

/-- `⟨P E, Q E⟩ = τ(E P Q)` when `E` is a projection: how the arguments move a projection from
one side of the inner product to the other. -/
theorem re_hsInner_mul_mul_of_proj {E P Q : Matrix n n ℂ} (hE : star E = E) (hEid : E * E = E)
    (hP : star P = P) : (hsInner (P * E) (Q * E)).re = ntr (E * P * Q) := by
  rw [re_hsInner_eq, ← Matrix.star_eq_conjTranspose, star_mul, hE, hP,
    show E * P * (Q * E) = E * P * Q * E from by noncomm_ring, ntr_mul_comm,
    show E * (E * P * Q) = E * E * P * Q from by noncomm_ring, hEid]

/-- `⟨E, P E⟩ = τ(E P)` when `E` is a projection. -/
theorem re_hsInner_self_mul_of_proj {E P : Matrix n n ℂ} (hE : star E = E) (hEid : E * E = E) :
    (hsInner E (P * E)).re = ntr (E * P) := by
  rw [re_hsInner_eq, ← Matrix.star_eq_conjTranspose, hE,
    show E * (P * E) = E * P * E from by noncomm_ring, ntr_mul_comm,
    show E * (E * P) = E * E * P from by noncomm_ring, hEid]

/-- `⟨P E, E⟩ = τ(E P)` when `E` and `P` are projections. -/
theorem re_hsInner_mul_self_of_proj {E P : Matrix n n ℂ} (hE : star E = E) (hEid : E * E = E)
    (hP : star P = P) : (hsInner (P * E) E).re = ntr (E * P) := by
  rw [re_hsInner_eq, ← Matrix.star_eq_conjTranspose, star_mul, hE, hP,
    show E * P * E = E * P * E from rfl, ntr_mul_comm,
    show E * (E * P) = E * E * P from by noncomm_ring, hEid]

/-- `⟨P Q, E⟩ = τ(E Q P)` for self-adjoint `P` and `Q`. -/
theorem re_hsInner_mul_of_proj {P Q E : Matrix n n ℂ} (hP : star P = P) (hQ : star Q = Q) :
    (hsInner (P * Q) E).re = ntr (E * Q * P) := by
  rw [re_hsInner_eq, ← Matrix.star_eq_conjTranspose, star_mul, hP, hQ, ntr_mul_comm,
    show E * (Q * P) = E * Q * P from by noncomm_ring]

section OneSub

variable [DecidableEq n]

theorem star_one_sub {P : Matrix n n ℂ} (hP : star P = P) : star (1 - P) = 1 - P := by
  rw [star_sub, star_one, hP]

theorem one_sub_mul_one_sub {P : Matrix n n ℂ} (hPid : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [show (1 - P) * (1 - P) = 1 - P - P + P * P from by noncomm_ring, hPid]
  abel

end OneSub

/-! ## The closeness estimate

The one inequality the soundness argument needs, and the only place a Cauchy--Schwarz is
spent before the value comparison. Three families of projections: `O` a measurement, and `C`,
`D` such that the products `C D` are a measurement too. Then the squared distance between
`C_i D_i` and `O_i` is bounded by three times the two *disagreements* `τ(O_i(1 - D_i))` and
`τ(O_i(1 - C_i))` --- linearly, with no square root. Writing `C_i O_i = O_i - X_i` and
`D_i O_i = O_i - Y_i`, the two disagreements are exactly `∑ ‖X_i‖²` and `∑ ‖Y_i‖²`, and the
only term that is not one of them is `∑ ⟨Y_i, X_i⟩`, which Cauchy--Schwarz and the
arithmetic-geometric mean inequality bound by half their sum. -/

section Estimate

variable [DecidableEq n]

theorem sum_hsNormSq_sub_le {ι : Type*} [Fintype ι] (O C D : ι → Matrix n n ℂ)
    (hO : ∀ i, star (O i) = O i) (hOid : ∀ i, O i * O i = O i)
    (hC : ∀ i, star (C i) = C i) (hCid : ∀ i, C i * C i = C i)
    (hD : ∀ i, star (D i) = D i) (hDid : ∀ i, D i * D i = D i)
    (hOsum : ∑ i, ntr (O i) = 1) (hCDsum : ∑ i, ntr (C i * D i) = 1) :
    ∑ i, hsNormSq (C i * D i - O i)
      ≤ 3 * ((∑ i, ntr (O i * (1 - D i))) + ∑ i, ntr (O i * (1 - C i))) := by
  -- the two error families, and their squared norms
  have hX : ∀ i, hsNormSq ((1 - C i) * O i) = ntr (O i * (1 - C i)) := fun i => by
    rw [hsNormSq_mul_of_proj (star_one_sub (hC i)) (one_sub_mul_one_sub (hCid i)) (hO i) (hOid i),
      ntr_mul_comm]
  have hY : ∀ i, hsNormSq ((1 - D i) * O i) = ntr (O i * (1 - D i)) := fun i => by
    rw [hsNormSq_mul_of_proj (star_one_sub (hD i)) (one_sub_mul_one_sub (hDid i)) (hO i) (hOid i),
      ntr_mul_comm]
  have hαnn : 0 ≤ ∑ i, ntr (O i * (1 - D i)) := by
    rw [Finset.sum_congr rfl fun i _ => (hY i).symm]
    exact Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  have hβnn : 0 ≤ ∑ i, ntr (O i * (1 - C i)) := by
    rw [Finset.sum_congr rfl fun i _ => (hX i).symm]
    exact Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  -- the left-hand side, term by term
  have hlhs : ∑ i, hsNormSq (C i * D i - O i)
      = 2 - 2 * ∑ i, ntr (O i * D i * C i) := by
    have hterm : ∀ i, hsNormSq (C i * D i - O i)
        = ntr (C i * D i) - 2 * ntr (O i * D i * C i) + ntr (O i) := fun i => by
      rw [hsNormSq_sub, hsNormSq_mul_of_proj (hC i) (hCid i) (hD i) (hDid i),
        re_hsInner_mul_of_proj (hC i) (hD i), hsNormSq_of_proj (hO i) (hOid i)]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    rw [show (∑ i, (ntr (C i * D i) - 2 * ntr (O i * D i * C i) + ntr (O i)))
        = ((∑ i, ntr (C i * D i)) - ∑ i, 2 * ntr (O i * D i * C i)) + ∑ i, ntr (O i) from by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib], hOsum, hCDsum,
      ← Finset.mul_sum]
    ring
  -- the triple trace, expanded through the two error families
  have hmid : ∑ i, ntr (O i * D i * C i)
      = 1 - (∑ i, ntr (O i * (1 - C i))) - (∑ i, ntr (O i * (1 - D i)))
        + ∑ i, (hsInner ((1 - D i) * O i) ((1 - C i) * O i)).re := by
    have hsplit : ∀ i, ntr (O i * D i * C i)
        = ntr (O i) - ntr (O i * (1 - C i)) - ntr (O i * (1 - D i))
          + (hsInner ((1 - D i) * O i) ((1 - C i) * O i)).re := fun i => by
      rw [← re_hsInner_mul_mul_of_proj (hO i) (hOid i) (hD i),
        show D i * O i = O i - (1 - D i) * O i from by noncomm_ring,
        show C i * O i = O i - (1 - C i) * O i from by noncomm_ring,
        re_hsInner_sub_left, re_hsInner_sub_right, re_hsInner_sub_right,
        ← hsNormSq_eq_re_hsInner_self, hsNormSq_of_proj (hO i) (hOid i),
        re_hsInner_self_mul_of_proj (hO i) (hOid i),
        re_hsInner_mul_self_of_proj (hO i) (hOid i) (star_one_sub (hD i))]
      ring
    rw [Finset.sum_congr rfl fun i _ => hsplit i]
    rw [show (∑ i, (ntr (O i) - ntr (O i * (1 - C i)) - ntr (O i * (1 - D i))
          + (hsInner ((1 - D i) * O i) ((1 - C i) * O i)).re))
        = (((∑ i, ntr (O i)) - ∑ i, ntr (O i * (1 - C i))) - ∑ i, ntr (O i * (1 - D i)))
          + ∑ i, (hsInner ((1 - D i) * O i) ((1 - C i) * O i)).re from by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib], hOsum]
  -- Cauchy--Schwarz on the one remaining term
  have hcs : |∑ i, (hsInner ((1 - D i) * O i) ((1 - C i) * O i)).re|
      ≤ √(∑ i, ntr (O i * (1 - D i))) * √(∑ i, ntr (O i * (1 - C i))) := by
    refine (sum_abs_re_hsInner_le univ (fun i => (1 - D i) * O i)
      (fun i => (1 - C i) * O i)).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => hY i, Finset.sum_congr rfl fun i _ => hX i]
  -- and the arithmetic-geometric mean inequality
  have hamgm : √(∑ i, ntr (O i * (1 - D i))) * √(∑ i, ntr (O i * (1 - C i)))
      ≤ ((∑ i, ntr (O i * (1 - D i))) + ∑ i, ntr (O i * (1 - C i))) / 2 := by
    rw [← Real.sqrt_mul hαnn]
    calc √((∑ i, ntr (O i * (1 - D i))) * ∑ i, ntr (O i * (1 - C i)))
        ≤ √((((∑ i, ntr (O i * (1 - D i))) + ∑ i, ntr (O i * (1 - C i))) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((∑ i, ntr (O i * (1 - D i)))
            - ∑ i, ntr (O i * (1 - C i)))])
      _ = ((∑ i, ntr (O i * (1 - D i))) + ∑ i, ntr (O i * (1 - C i))) / 2 :=
          Real.sqrt_sq (by positivity)
  rw [hlhs, hmid]
  have := abs_le.mp hcs
  linarith [this.1, this.2]

omit [DecidableEq n] in
/-- **Close measurements have close values**: the measurement-level statement of
`fact:approx-implies-close-value` (from [NW19, Fact 4.31]), in the one direction the soundness
argument needs and in the synchronous setting, where the products `C_i D_i` are automatically a
measurement. **The square root is spent here, and only here.** -/
theorem sum_ntr_mul_ge {ι : Type*} [Fintype ι] (O C D : ι → Matrix n n ℂ) (acc : Finset ι)
    (hO : ∀ i, star (O i) = O i) (hOid : ∀ i, O i * O i = O i)
    (hC : ∀ i, star (C i) = C i) (hCid : ∀ i, C i * C i = C i)
    (hD : ∀ i, star (D i) = D i) (hDid : ∀ i, D i * D i = D i)
    (hOsum : ∑ i, ntr (O i) = 1) :
    (∑ i ∈ acc, ntr (O i)) - 2 * √(∑ i, hsNormSq (C i * D i - O i))
      ≤ ∑ i ∈ acc, ntr (C i * D i) := by
  have hOnn : ∀ i, 0 ≤ ntr (O i) := fun i => by
    rw [← hsNormSq_of_proj (hO i) (hOid i)]
    exact hsNormSq_nonneg _
  have hterm : ∀ i, ntr (C i * D i)
      = ntr (O i) + 2 * (hsInner (O i) (C i * D i - O i)).re
        + hsNormSq (C i * D i - O i) := fun i => by
    have h1 : hsNormSq (O i + (C i * D i - O i))
        = hsNormSq (O i) + 2 * (hsInner (O i) (C i * D i - O i)).re
          + hsNormSq (C i * D i - O i) := hsNormSq_add _ _
    rw [show O i + (C i * D i - O i) = C i * D i from by abel] at h1
    rw [← hsNormSq_mul_of_proj (hC i) (hCid i) (hD i) (hDid i), h1,
      hsNormSq_of_proj (hO i) (hOid i)]
  have hsum : ∑ i ∈ acc, ntr (C i * D i)
      = (∑ i ∈ acc, ntr (O i)) + 2 * (∑ i ∈ acc, (hsInner (O i) (C i * D i - O i)).re)
        + ∑ i ∈ acc, hsNormSq (C i * D i - O i) := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hEnn : 0 ≤ ∑ i ∈ acc, hsNormSq (C i * D i - O i) :=
    Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  have hcs : |∑ i ∈ acc, (hsInner (O i) (C i * D i - O i)).re|
      ≤ √(∑ i ∈ acc, hsNormSq (O i)) * √(∑ i ∈ acc, hsNormSq (C i * D i - O i)) :=
    sum_abs_re_hsInner_le acc _ _
  have h3 : √(∑ i ∈ acc, hsNormSq (O i)) ≤ 1 := by
    rw [Finset.sum_congr rfl fun i _ => hsNormSq_of_proj (hO i) (hOid i), ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [← hOsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hOnn i
  have h4 : √(∑ i ∈ acc, hsNormSq (C i * D i - O i))
      ≤ √(∑ i, hsNormSq (C i * D i - O i)) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => hsNormSq_nonneg _)
  have hmul : √(∑ i ∈ acc, hsNormSq (O i)) * √(∑ i ∈ acc, hsNormSq (C i * D i - O i))
      ≤ 1 * √(∑ i, hsNormSq (C i * D i - O i)) :=
    mul_le_mul h3 h4 (Real.sqrt_nonneg _) zero_le_one
  rw [hsum]
  have hb := abs_le.mp hcs
  rw [one_mul] at hmul
  linarith [hb.1, hb.2]

end Estimate

/-! ## The averaging step -/

/-- `𝔼_μ √f ≤ √(𝔼_μ 1) · √(𝔼_μ f)`, which for a probability distribution is Jensen's
inequality for the square root. It is Cauchy--Schwarz applied to `√μ` and `√(μ f)`. -/
theorem sum_mul_sqrt_le {ι : Type*} (s : Finset ι) (μ f : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, μ i * √(f i) ≤ √(∑ i ∈ s, μ i) * √(∑ i ∈ s, μ i * f i) := by
  have key : ∀ i, μ i * √(f i) = √(μ i) * √(μ i * f i) := by
    intro i
    rw [Real.sqrt_mul (hμ i), ← mul_assoc, Real.mul_self_sqrt (hμ i)]
  rw [Finset.sum_congr rfl fun i _ => key i]
  exact Real.sum_sqrt_mul_sqrt_le _ hμ (fun i => mul_nonneg (hμ i) (hf i))

/-- `(∑ t)² ≤ n ∑ t²`, Cauchy--Schwarz against the constant `1`. This is the form the
outcome-set steps use: a sum over the answers costs a factor `|𝒜|` when squared. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, t i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, t i ^ 2 := by
  have h1 : ∑ i, t i = ∑ i, √(1 : ℝ) * √(t i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_one, one_mul, Real.sqrt_sq (ht i)]
  have h2 := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset ι) (f := fun _ => (1 : ℝ))
    (g := fun i => t i ^ 2) (fun _ => zero_le_one) (fun i => sq_nonneg _)
  rw [← h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have hs : (0 : ℝ) ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (∑ i, t i) ^ 2
      ≤ (√(Fintype.card ι : ℝ) * √(∑ i, t i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ht i) h2 2
    _ = (Fintype.card ι : ℝ) * ∑ i, t i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hs]

end MIPRE

end

/- MIPRE.Foundations.Weyl -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Generalized Pauli operators over a field of characteristic two

The paper's `sec:generalized-pauli`: for `a ∈ F_q^n` the `X`-type operator shifts the
computational basis of `(C^q)^{⊗ n}` by `a`, the `Z`-type operator is diagonal with the phase
`ω^{tr(a · b)}`, and the two families *twisted-commute*,
`τ^X(a) τ^Z(b) = ω^{-tr(a · b)} τ^Z(b) τ^X(a)`.

This is the missing half of the Pauli basis test's infrastructure. `MIPRE/LCS/Pauli.lean` is the
`2 × 2` Pauli matrices for the Magic Square; what the appendix's expansion stage and its swap
isometry both run on is the `F_q` Weyl system, and that is this file.

## Two deliberate restrictions

**Characteristic two.** The paper states the construction over `F_p` with `ω = e^{2πi/p}` and
then specializes. This file is only the `p = 2` case, where `ω = -1` and every phase is the real
sign `MIPRE.sgn` of `MIPRE/Foundations/Sign.lean`. That is not a loss for this project: the
Pauli basis test's parameters are *admissible* (`def:admissible`), which means `q = 2^k`, and no
consumer instantiates it elsewhere. What it buys is large — there are no roots of unity, the
operators are self-adjoint involutions rather than order-`p` unitaries, so they are genuine
`±1`-observables, and `(τ^W(a))² = 1` is where the paper needs `(σ^W(a))^p = I`.

**One matrix, not an iterated Kronecker product.** `(C^q)^{⊗ n}` is presented as
`Matrix (n → F) (n → F) C`: the basis of the `n`-fold tensor power is indexed by the functions
`n → F`, which *is* `F_q^n`. So `τ^W(a)` is a single matrix and the `n`-register statements are
the one-register statements with no associativity bookkeeping. The index type `n` is an arbitrary
finite type rather than `Fin n`, which is what lets the Pauli basis test use it at
`n = (Fin m → Bool)`, the indexing `MIPRE.LowDegree` already uses for `F_q^M` with `M = 2^m`.

## What is here

`wX`, `wZ`, the group laws, self-adjointness, involutivity, unitarity, and the twisted
commutation `wX_mul_wZ`. Then the `Z`-eigenbasis projectors, the expansion of `wZ` in them, and
the Fourier inversion that recovers a projector from an average of operators --- the identity the
expansion stage's `E_r (-1)^{tr(ar)} Ŵ^r(u)` is an instance of. The `X` side and the maximally
entangled state come next; they go through the Fourier transform conjugating one family into the
other.
-/

noncomputable section

namespace MIPRE.Weyl

open Finset Matrix

/-! ## Characteristic two

`Algebra (ZMod 2) F` is the whole of the hypothesis: the algebra map from a field is injective,
so `F` has characteristic two, and every element is its own additive inverse. -/

section CharTwo

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : Type*}

theorem two_eq_zero : (2 : F) = 0 := by
  have h : ((2 : ℕ) : F) = 0 := by
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    calc ((2 : ℕ) : F) = algebraMap (ZMod 2) F ((2 : ℕ) : ZMod 2) := (map_natCast _ 2).symm
      _ = 0 := by rw [h2, map_zero]
  simpa using h

theorem add_self (x : F) : x + x = 0 := by
  rw [← two_mul, two_eq_zero, zero_mul]

theorem add_add_cancel (x y : F) : x + y + y = x := by
  rw [add_assoc, add_self, add_zero]

theorem add_self_vec (a : n → F) : a + a = 0 := by
  funext l; exact add_self (a l)

theorem add_add_cancel_vec (a b : n → F) : a + b + b = a := by
  funext l; exact add_add_cancel (a l) (b l)

/-- In characteristic two a sum vanishes exactly when the two summands agree. -/
theorem add_eq_zero_iff (x y : F) : x + y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h, add_self]⟩
  calc x = x + y + y := (add_add_cancel x y).symm
    _ = y := by rw [h, zero_add]

theorem add_eq_zero_iff_vec (a b : n → F) : a + b = 0 ↔ a = b := by
  refine ⟨fun h => funext fun l => (add_eq_zero_iff (a l) (b l)).mp (congrFun h l),
    fun h => by rw [h, add_self_vec]⟩

end CharTwo

/-! ## The bilinear form

`trDot a b = tr_{q → 2}(a · b)`, the `F_2`-valued form the phases are built from. It is the
symmetric bilinear form that decides commutation, and `trDotL` is it as a linear functional,
which is the shape `card_filter_ker_mul'` consumes. -/

section Form

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : Type*} [Fintype n]

/-- `tr_{q → 2}(a · b)` for `a, b ∈ F_q^n`. -/
def trDot (a b : n → F) : ZMod 2 := Algebra.trace (ZMod 2) F (∑ l, a l * b l)

theorem trDot_comm (a b : n → F) : trDot a b = trDot b a := by
  rw [trDot, trDot, Finset.sum_congr rfl fun l _ => mul_comm (a l) (b l)]

@[simp] theorem trDot_zero_left (b : n → F) : trDot (0 : n → F) b = 0 := by
  simp [trDot]

@[simp] theorem trDot_zero_right (a : n → F) : trDot a (0 : n → F) = 0 := by
  simp [trDot]

theorem trDot_add_left (a a' b : n → F) : trDot (a + a') b = trDot a b + trDot a' b := by
  rw [trDot, trDot, trDot, ← map_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [add_mul]

theorem trDot_add_right (a b b' : n → F) : trDot a (b + b') = trDot a b + trDot a b' := by
  rw [trDot_comm, trDot_add_left, trDot_comm b a, trDot_comm b' a]

/-- The form against a fixed `b`, as an `F_2`-linear functional. -/
def trDotL (b : n → F) : (n → F) →ₗ[ZMod 2] ZMod 2 where
  toFun a := trDot a b
  map_add' a a' := trDot_add_left a a' b
  map_smul' c a := by
    rcases (show c = 0 ∨ c = 1 from by revert c; decide) with rfl | rfl
    · simp
    · simp

@[simp] theorem trDotL_apply (b a : n → F) : trDotL b a = trDot a b := rfl

end Form

section Operators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The operators

The section's variables are what `Matrix (n → F) (n → F) ℂ` needs in order to exist at all ---
`DecidableEq (n → F)` for the diagonal and the identity, `Fintype (n → F)` for a matrix product ---
so the `rfl`-level lemmas below do not each use all of them. The linter is silenced for the
section rather than `omit`-ed a dozen times. -/

set_option linter.unusedSectionVars false

/-- **The `X`-type Weyl operator**: the shift of the computational basis by `a`. -/
def wX (a : n → F) : Matrix (n → F) (n → F) ℂ :=
  Matrix.of fun j i => if j = i + a then 1 else 0

/-- **The `Z`-type Weyl operator**: diagonal, with the sign `(-1)^{tr(b · i)}`. -/
def wZ (b : n → F) : Matrix (n → F) (n → F) ℂ :=
  Matrix.diagonal fun i => sgn (trDot b i)

@[simp] theorem wX_apply (a : n → F) (j i : n → F) :
    wX a j i = if j = i + a then 1 else 0 := rfl

@[simp] theorem wZ_apply (b : n → F) (j i : n → F) :
    wZ b j i = if j = i then sgn (trDot b i) else 0 := by
  rw [wZ, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-! ### The group laws -/

@[simp] theorem wX_zero : wX (0 : n → F) = 1 := by
  ext j i
  rw [wX_apply, add_zero, Matrix.one_apply]

@[simp] theorem wZ_zero : wZ (0 : n → F) = 1 := by
  ext j i
  rw [wZ_apply, trDot_zero_left, sgn_zero, Matrix.one_apply]

theorem wX_mul_wX (a a' : n → F) : wX a * wX a' = wX (a + a') := by
  ext j i
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i + a') (fun k _ hk => by
      rw [show wX a' k i = 0 from by rw [wX_apply, if_neg hk], mul_zero])
    fun h => absurd (Finset.mem_univ _) h]
  rw [wX_apply, wX_apply, if_pos rfl, mul_one, wX_apply]
  congr 1
  rw [add_comm a a', add_assoc]

theorem wZ_mul_wZ (b b' : n → F) : wZ b * wZ b' = wZ (b + b') := by
  rw [wZ, wZ, wZ, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [trDot_add_left, sgn_add]

@[simp] theorem wX_mul_self (a : n → F) : wX a * wX a = 1 := by
  rw [wX_mul_wX, add_self_vec, wX_zero]

@[simp] theorem wZ_mul_self (b : n → F) : wZ b * wZ b = 1 := by
  rw [wZ_mul_wZ, add_self_vec, wZ_zero]

/-! ### Self-adjointness and unitarity -/

@[simp] theorem wX_conjTranspose (a : n → F) : (wX a)ᴴ = wX a := by
  ext j i
  rw [Matrix.conjTranspose_apply, wX_apply, wX_apply]
  by_cases h : j = i + a
  · rw [if_pos h, if_pos (by rw [h, add_add_cancel_vec]), star_one]
  · rw [if_neg h, if_neg (fun hh : i = j + a => h (by rw [hh, add_add_cancel_vec])), star_zero]

@[simp] theorem wZ_conjTranspose (b : n → F) : (wZ b)ᴴ = wZ b := by
  ext j i
  rw [Matrix.conjTranspose_apply, wZ_apply, wZ_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm, h, star_sgn]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem wX_isUnitary (a : n → F) : (wX a)ᴴ * wX a = 1 := by
  rw [wX_conjTranspose, wX_mul_self]

theorem wZ_isUnitary (b : n → F) : (wZ b)ᴴ * wZ b = 1 := by
  rw [wZ_conjTranspose, wZ_mul_self]

/-! ### Within a family the operators commute -/

theorem wX_comm (a a' : n → F) : wX a * wX a' = wX a' * wX a := by
  rw [wX_mul_wX, wX_mul_wX, add_comm]

theorem wZ_comm (b b' : n → F) : wZ b * wZ b' = wZ b' * wZ b := by
  rw [wZ_mul_wZ, wZ_mul_wZ, add_comm]

/-! ### The twisted commutation relation

The paper's `eq:twisted-fq`. In characteristic two the phase `ω^{-tr(a·b)}` is `(-1)^{tr(a·b)}`
and there is no sign to track on the exponent. -/

/-- **`τ^X(a) τ^Z(b) = (-1)^{tr(a · b)} τ^Z(b) τ^X(a)`.** -/
theorem wX_mul_wZ (a b : n → F) :
    wX a * wZ b = sgn (trDot a b) • (wZ b * wX a) := by
  ext j i
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  -- the left product picks out `k = i`, the right one `k = j`
  rw [Finset.sum_eq_single i (fun k _ hk => by
      rw [show wZ b k i = 0 from by rw [wZ_apply, if_neg hk], mul_zero])
    fun h => absurd (Finset.mem_univ _) h]
  rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [show wZ b j k = 0 from by rw [wZ_apply, if_neg (Ne.symm hk)], zero_mul])
    fun h => absurd (Finset.mem_univ _) h]
  rw [wZ_apply, if_pos rfl, wZ_apply, if_pos rfl, smul_eq_mul, wX_apply]
  by_cases h : j = i + a
  · rw [if_pos h, one_mul, mul_one, h, trDot_add_right, sgn_add, trDot_comm a b,
      mul_comm (sgn (trDot b i)) (sgn (trDot b a)), ← mul_assoc, sgn_mul_self, one_mul]
  · rw [if_neg h, zero_mul, mul_zero, mul_zero]

/-- The anticommuting case: when the form is nonzero the two operators anticommute. -/
theorem wX_mul_wZ_of_ne (a b : n → F) (h : trDot a b = 1) :
    wX a * wZ b = -(wZ b * wX a) := by
  rw [wX_mul_wZ, h, sgn_one, neg_one_smul]

/-- The commuting case. -/
theorem wX_mul_wZ_of_eq (a b : n → F) (h : trDot a b = 0) :
    wX a * wZ b = wZ b * wX a := by
  rw [wX_mul_wZ, h, sgn_zero, one_smul]

/-! ## The cancellation lemma

The paper's `lem:cancellation` (Fact 3.2 of `NW19`) in the case that matters here: the character
`a ↦ (-1)^{tr(a · c)}` of `F_q^n` is trivial exactly when `c = 0`, and a nontrivial character sums
to zero. Its `\cnote` warns that the ambient space must be a subspace over the *base* field; here
it is the whole of `F_q^n` over `F_2`, so the hypothesis is met with nothing to check.

The count comes from `card_filter_ker_mul'`, which says the kernel of a nonzero `F_2`-functional
has index two --- exactly half the vectors give each sign, so they cancel. -/

theorem trDotL_ne_zero {c : n → F} (hc : c ≠ 0) : trDotL c ≠ 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
  -- the trace is surjective, so some `x` has `tr(x) = 1`; put it in coordinate `l`, scaled
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  intro h
  have : trDot (Pi.single l (x / c l)) c = 0 := by
    rw [← trDotL_apply c, h, LinearMap.zero_apply]
  rw [trDot, Finset.sum_eq_single l (fun k _ hk => by
      rw [Pi.single_eq_of_ne hk, zero_mul]) fun hmem => absurd (Finset.mem_univ l) hmem,
    Pi.single_eq_same, div_mul_cancel₀ _ hl, hx] at this
  exact one_ne_zero this

/-- **A nontrivial sign character sums to zero.** -/
theorem sum_sgn_trDot {c : n → F} (hc : c ≠ 0) :
    ∑ a : n → F, sgn (trDot a c) = 0 := by
  classical
  have hker := MIPRE.LowDegree.card_filter_ker_mul' (trDotL c) (trDotL_ne_zero hc)
  rw [ZMod.card] at hker
  have heq : #{r ∈ (univ : Finset (n → F)) | trDotL c r = 0}
      = #{a ∈ (univ : Finset (n → F)) | trDot a c = 0} := by congr 1
  rw [heq] at hker
  have hsplit : #{a ∈ (univ : Finset (n → F)) | trDot a c = 0}
      + #{a ∈ (univ : Finset (n → F)) | ¬ trDot a c = 0} = Fintype.card (n → F) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hcompl : #{a ∈ (univ : Finset (n → F)) | ¬ trDot a c = 0}
      = #{a ∈ (univ : Finset (n → F)) | trDot a c = 0} := by omega
  have hone : ∀ x : ZMod 2, ¬ x = 0 → x = 1 := by decide
  have h0 : ∑ a ∈ {a ∈ (univ : Finset (n → F)) | trDot a c = 0}, sgn (trDot a c)
      = (#{a ∈ (univ : Finset (n → F)) | trDot a c = 0} : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2, sgn_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ a ∈ {a ∈ (univ : Finset (n → F)) | ¬ trDot a c = 0}, sgn (trDot a c)
      = -(#{a ∈ (univ : Finset (n → F)) | trDot a c = 0} : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by
        rw [hone _ (Finset.mem_filter.mp ha).2, sgn_one],
      Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, hcompl]
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (n → F)) fun a => trDot a c = 0,
    h0, h1]
  ring

/-- The trivial character sums to the dimension of the space. -/
theorem sum_sgn_trDot_zero :
    ∑ b : n → F, sgn (trDot b (0 : n → F)) = (Fintype.card (n → F) : ℂ) := by
  rw [Finset.sum_congr rfl fun b (_ : b ∈ univ) => by rw [trDot_zero_right, sgn_zero],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! ## The `Z`-eigenbasis projectors, and the Fourier inversion

`zProj c` projects onto the computational basis vector `c`, and `wZ` expands in them with the
sign coefficients (`eq:pauli-obs-proj`). The inversion `eq:pauli-inversion-0` recovers a
projector from an average of operators; it is the identity `E_r (-1)^{tr(ar)} Ŵ^r(u)` of the
expansion stage, with the average over a *line* `r ↦ r · v` rather than over the whole space. -/

/-- The rank-one projector onto the computational basis vector `c`. -/
def zProj (c : n → F) : Matrix (n → F) (n → F) ℂ :=
  Matrix.diagonal fun i => if i = c then 1 else 0

@[simp] theorem zProj_apply (c j i : n → F) :
    zProj c j i = if j = i then (if i = c then 1 else 0) else 0 := by
  by_cases h : j = i
  · subst h
    rw [zProj, Matrix.diagonal_apply_eq, if_pos rfl]
  · rw [zProj, Matrix.diagonal_apply_ne _ h, if_neg h]

theorem sum_zProj : ∑ c : n → F, zProj (F := F) (n := n) c = 1 := by
  ext j i
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single j (fun c _ hc => by
        rw [zProj_apply, if_pos rfl, if_neg fun hh : j = c => hc hh.symm])
      fun hmem => absurd (Finset.mem_univ j) hmem,
      zProj_apply, if_pos rfl, if_pos rfl]
  · rw [if_neg h, Finset.sum_eq_zero fun c _ => by rw [zProj_apply, if_neg h]]

/-- **`wZ` expands in the computational-basis projectors** with the sign coefficients: the
paper's `eq:pauli-obs-proj`. -/
theorem wZ_eq_sum_zProj (b : n → F) :
    wZ b = ∑ c : n → F, sgn (trDot b c) • zProj c := by
  ext j i
  rw [wZ_apply, Matrix.sum_apply]
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single j (fun c _ hc => by
        rw [Matrix.smul_apply, zProj_apply, if_pos rfl,
          if_neg fun hh : j = c => hc hh.symm, smul_zero])
      fun hmem => absurd (Finset.mem_univ j) hmem,
      Matrix.smul_apply, zProj_apply, if_pos rfl, if_pos rfl, smul_eq_mul, mul_one]
  · rw [if_neg h, Finset.sum_eq_zero fun c _ => by
      rw [Matrix.smul_apply, zProj_apply, if_neg h, smul_zero]]

/-- **The Fourier inversion**, the paper's `eq:pauli-inversion-0`: averaging `wZ` against the
conjugate character recovers the projector onto a single computational basis vector. -/
theorem sum_sgn_smul_wZ (c : n → F) :
    (Fintype.card (n → F) : ℂ)⁻¹ • ∑ b : n → F, sgn (trDot b c) • wZ b = zProj c := by
  classical
  have hcard : (Fintype.card (n → F) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (n → F) := Fintype.card_pos
    exact_mod_cast this.ne'
  -- expand each `wZ b` and exchange the two sums
  have hexp : ∑ b : n → F, sgn (trDot b c) • wZ b
      = ∑ c' : n → F, (∑ b : n → F, sgn (trDot b (c + c'))) • zProj c' := by
    rw [Finset.sum_congr rfl fun b (_ : b ∈ univ) => by
      rw [wZ_eq_sum_zProj b, Finset.smul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_congr rfl fun b (_ : b ∈ univ) => by
      rw [smul_smul, ← sgn_add, ← trDot_add_right], ← Finset.sum_smul]
  rw [hexp]
  -- every term but `c' = c` cancels
  rw [Finset.sum_eq_single c (fun c' _ hc' => by
      rw [sum_sgn_trDot (c := c + c')
        fun h => hc' (((add_eq_zero_iff_vec c c').mp h).symm), zero_smul])
    fun hmem => absurd (Finset.mem_univ c) hmem]
  rw [add_self_vec, sum_sgn_trDot_zero, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-! ## The spectral projectors, once for both families

Everything the appendix does with the eigenbasis projectors of one family uses only three facts
about it: it represents the additive group of `F_q^n`, its operators are self-adjoint, and the
identity sits at `0`. `IsWeylFamily` is those three, `proj` is the Fourier average that builds the
projectors out of them, and the spectral statements are then proved once. `wZ` is one instance and
`wX` the other, so the paper's Fourier transform conjugating one family into the other is not
needed to reach the `X`-side projectors --- worth avoiding, since that transform carries a
`q^{-1/2}` and would put a square root into matrix entries. -/

/-- A family of self-adjoint operators indexed by `F_q^n` representing its additive group. The
two Weyl families are the instances, and the spectral theory needs nothing else. -/
structure IsWeylFamily (w : (n → F) → Matrix (n → F) (n → F) ℂ) : Prop where
  /-- The family is a homomorphism from the additive group. -/
  map_add : ∀ a a', w (a + a') = w a * w a'
  /-- The identity sits at `0`. -/
  map_zero : w 0 = 1
  /-- Every operator is self-adjoint. -/
  selfAdjoint : ∀ a, (w a)ᴴ = w a

theorem isWeylFamily_wZ : IsWeylFamily (wZ (F := F) (n := n)) where
  map_add a a' := (wZ_mul_wZ a a').symm
  map_zero := wZ_zero
  selfAdjoint := wZ_conjTranspose

theorem isWeylFamily_wX : IsWeylFamily (wX (F := F) (n := n)) where
  map_add a a' := (wX_mul_wX a a').symm
  map_zero := wX_zero
  selfAdjoint := wX_conjTranspose

theorem card_ne_zero : (Fintype.card (n → F) : ℂ) ≠ 0 := by
  have : 0 < Fintype.card (n → F) := Fintype.card_pos
  exact_mod_cast this.ne'

/-- **The spectral projector** of a Weyl family at the eigenvalue pattern `e`: the Fourier average
of the family against the character of `e`. For `wZ` it is `zProj e` (`proj_wZ`); for `wX` it is
the projector onto the `X`-eigenbasis vector the paper writes `|e_X⟩`. -/
def proj (w : (n → F) → Matrix (n → F) (n → F) ℂ) (e : n → F) :
    Matrix (n → F) (n → F) ℂ :=
  (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, sgn (trDot a e) • w a

/-- The defining Fourier average, as a rewrite. -/
theorem proj_def (w : (n → F) → Matrix (n → F) (n → F) ℂ) (e : n → F) :
    proj w e = (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, sgn (trDot a e) • w a := rfl

/-- The `Z`-family's spectral projectors are the computational-basis ones. -/
theorem proj_wZ (c : n → F) : proj (wZ (F := F) (n := n)) c = zProj c :=
  sum_sgn_smul_wZ c

variable {w : (n → F) → Matrix (n → F) (n → F) ℂ}

/-- **A projector absorbs its own family's operators**, up to the sign: one reindexing. -/
theorem proj_mul (hw : IsWeylFamily w) (e a : n → F) :
    proj w e * w a = sgn (trDot a e) • proj w e := by
  classical
  rw [proj_def w e, Matrix.smul_mul, Finset.sum_mul,
    Finset.sum_congr rfl fun b (_ : b ∈ univ) => by rw [Matrix.smul_mul, ← hw.map_add],
    Fintype.sum_equiv (Equiv.addRight a) _ (fun c => sgn (trDot (c + a) e) • w c) fun b => by
      rw [Equiv.coe_addRight, add_add_cancel_vec],
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => by
      rw [trDot_add_left, sgn_add, mul_comm, ← smul_smul],
    ← Finset.smul_sum, smul_comm, ← proj_def w e]

/-- **The projectors are mutually orthogonal idempotents.** -/
theorem proj_mul_proj (hw : IsWeylFamily w) (e e' : n → F) :
    proj w e * proj w e' = if e = e' then proj w e else 0 := by
  classical
  rw [proj_def w e', Matrix.mul_smul, Finset.mul_sum,
    Finset.sum_congr rfl fun a (_ : a ∈ univ) => by
      rw [Matrix.mul_smul, proj_mul hw e a, smul_smul, ← sgn_add, ← trDot_add_right],
    ← Finset.sum_smul]
  by_cases h : e = e'
  · subst h
    rw [if_pos rfl, add_self_vec,
      Finset.sum_congr rfl fun a (_ : a ∈ univ) => by rw [trDot_zero_right, sgn_zero],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_smul,
      inv_mul_cancel₀ card_ne_zero, one_smul]
  · rw [if_neg h, sum_sgn_trDot (c := e' + e) fun hh =>
      h (((add_eq_zero_iff_vec e' e).mp hh).symm), zero_smul, smul_zero]

/-- **The projectors of a Weyl family sum to the identity.** -/
theorem sum_proj (hw : IsWeylFamily w) : ∑ e : n → F, proj w e = 1 := by
  classical
  simp only [proj_def]
  rw [← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_eq_single (0 : n → F) (fun a _ ha => by
      rw [← Finset.sum_smul, Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
        rw [trDot_comm a e], sum_sgn_trDot ha, zero_smul])
      fun hmem => absurd (Finset.mem_univ (0 : n → F)) hmem,
    hw.map_zero, ← Finset.sum_smul,
    Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [trDot_zero_left, sgn_zero],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_smul,
    inv_mul_cancel₀ card_ne_zero, one_smul]

/-- **A Weyl operator expands in its own projectors** with the sign coefficients: the paper's
`eq:pauli-obs-proj` for either family.

The group law is *not* used: this is pure Fourier inversion on the index group, and holds for any
family at all. What the group law buys is that the projectors are then mutually orthogonal
(`proj_mul_proj`), which is what makes them a measurement. -/
theorem eq_sum_proj (a : n → F) :
    w a = ∑ e : n → F, sgn (trDot a e) • proj w e := by
  classical
  simp only [proj_def]
  rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
      rw [smul_comm, Finset.smul_sum,
        Finset.sum_congr rfl fun b (_ : b ∈ univ) => by
          rw [smul_smul, ← sgn_add, ← trDot_add_left]],
    ← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_eq_single a (fun b _ hb => by
      rw [← Finset.sum_smul,
        Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [trDot_comm (a + b) e],
        sum_sgn_trDot (c := a + b) fun hh => hb (((add_eq_zero_iff_vec a b).mp hh).symm),
        zero_smul])
      fun hmem => absurd (Finset.mem_univ a) hmem,
    add_self_vec, ← Finset.sum_smul,
    Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [trDot_zero_left, sgn_zero],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_smul,
    inv_mul_cancel₀ card_ne_zero, one_smul]

/-- The projectors are self-adjoint. -/
theorem proj_conjTranspose (hw : IsWeylFamily w) (e : n → F) : (proj w e)ᴴ = proj w e := by
  classical
  rw [proj_def w e, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Finset.sum_congr rfl fun a (_ : a ∈ univ) => by
      rw [Matrix.conjTranspose_smul, hw.selfAdjoint a, star_sgn]]
  congr 1
  simp

/-- **The `X`-side projectors**, the paper's `|e_X⟩⟨e_X|`. -/
def xProj (e : n → F) : Matrix (n → F) (n → F) ℂ := proj (wX (F := F) (n := n)) e

theorem sum_xProj : ∑ e : n → F, xProj (F := F) e = 1 := sum_proj isWeylFamily_wX

theorem wX_eq_sum_xProj (a : n → F) :
    wX a = ∑ e : n → F, sgn (trDot a e) • xProj (F := F) e :=
  eq_sum_proj a

theorem xProj_mul_xProj (e e' : n → F) :
    xProj (F := F) e * xProj e' = if e = e' then xProj e else 0 :=
  proj_mul_proj isWeylFamily_wX e e'

theorem xProj_conjTranspose (e : n → F) : (xProj (F := F) e)ᴴ = xProj e :=
  proj_conjTranspose isWeylFamily_wX e

/-! ## The syndrome projectors

The expansion stage does not average the Weyl family over the whole of `F_q^n`: it averages over
the *line* `r ↦ r · v` for a fixed `v ∈ F_q^n`, against the character of a field element `a`. What
comes out is the projector onto the eigenvectors whose `F_q`-valued pairing with `v` is `a` --- the
paper's `τ^{W,u}_a = τ^W_{[g_·(u) = a]}` of `eq:qld-point-obs-def`, at `v = ind_m(u)`. -/

/-- The `F_q`-valued pairing, before the trace. -/
def dotF (a b : n → F) : F := ∑ l, a l * b l

theorem dotF_comm (a b : n → F) : dotF a b = dotF b a :=
  Finset.sum_congr rfl fun l _ => mul_comm (a l) (b l)

/-- Scaling one argument of the pairing pulls the scalar out. -/
theorem trDot_smul (r : F) (v e : n → F) :
    trDot (r • v) e = Algebra.trace (ZMod 2) F (r * dotF v e) := by
  rw [trDot, dotF, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The trace against a fixed field element, as an `F_2`-linear functional on `F_q`. -/
def trMulL (x : F) : F →ₗ[ZMod 2] ZMod 2 where
  toFun r := Algebra.trace (ZMod 2) F (r * x)
  map_add' r r' := by rw [add_mul, map_add]
  map_smul' c r := by
    rcases (show c = 0 ∨ c = 1 from by revert c; decide) with rfl | rfl
    · simp
    · simp

theorem trMulL_ne_zero {x : F} (hx : x ≠ 0) : trMulL x ≠ 0 := by
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod 2) F 1
  intro h
  have h0 : Algebra.trace (ZMod 2) F ((y / x) * x) = 0 := by
    have := congrFun (congrArg (fun t : F →ₗ[ZMod 2] ZMod 2 => t.toFun) h) (y / x)
    simpa [trMulL] using this
  rw [div_mul_cancel₀ _ hx, hy] at h0
  exact one_ne_zero h0

/-- **A nonzero sign character of a finite `F_2`-space sums to zero.** `sum_sgn_trDot` and
`sum_sgn_trMul` are its two instances; the content is the index-two kernel of
`card_filter_ker_mul'`. -/
theorem sum_sgn_linear {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] (τ : V →ₗ[ZMod 2] ZMod 2) (hτ : τ ≠ 0) : ∑ v : V, sgn (τ v) = 0 := by
  classical
  have hker := MIPRE.LowDegree.card_filter_ker_mul' τ hτ
  rw [ZMod.card] at hker
  have hsplit : #{v ∈ (univ : Finset V) | τ v = 0} + #{v ∈ (univ : Finset V) | ¬ τ v = 0}
      = Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hcompl : #{v ∈ (univ : Finset V) | ¬ τ v = 0} = #{v ∈ (univ : Finset V) | τ v = 0} := by
    omega
  have hone : ∀ x : ZMod 2, ¬ x = 0 → x = 1 := by decide
  have h0 : ∑ v ∈ {v ∈ (univ : Finset V) | τ v = 0}, sgn (τ v)
      = (#{v ∈ (univ : Finset V) | τ v = 0} : ℂ) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2, sgn_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ v ∈ {v ∈ (univ : Finset V) | ¬ τ v = 0}, sgn (τ v)
      = -(#{v ∈ (univ : Finset V) | τ v = 0} : ℂ) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hone _ (Finset.mem_filter.mp hv).2, sgn_one],
      Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, hcompl]
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset V) fun v => τ v = 0, h0, h1]
  ring

/-- The one-field cancellation: the `r`-average of the sign of `tr(r x)` vanishes unless `x = 0`. -/
theorem sum_sgn_trMul {x : F} (hx : x ≠ 0) :
    ∑ r : F, sgn (Algebra.trace (ZMod 2) F (r * x)) = 0 :=
  sum_sgn_linear (trMulL x) (trMulL_ne_zero hx)

theorem sum_sgn_trMul_zero :
    ∑ r : F, sgn (Algebra.trace (ZMod 2) F (r * (0 : F))) = (Fintype.card F : ℂ) := by
  rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by rw [mul_zero, map_zero, sgn_zero],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **A coarse-graining of the eigenbasis measurement**: the sum of the spectral projectors over
a level set of an arbitrary label `φ`. The syndrome projector below is this at
`φ = ⟨·, v⟩`, and the expansion stage's line measurements are this at the label ``restriction of
the low-degree encoding to the line''. -/
def synOf {C : Type*} [DecidableEq C] (w : (n → F) → Matrix (n → F) (n → F) ℂ)
    (φ : (n → F) → C) (o : C) : Matrix (n → F) (n → F) ℂ :=
  ∑ e ∈ univ.filter fun e => φ e = o, proj w e

/-- **The syndrome projector**: onto the eigenvectors whose pairing with `v` is `a`. The paper's
`eq:qld-point-obs-def`. -/
def syn (w : (n → F) → Matrix (n → F) (n → F) ℂ) (v : n → F) (a : F) :
    Matrix (n → F) (n → F) ℂ :=
  ∑ e ∈ univ.filter fun e => dotF e v = a, proj w e

/-- The syndrome projector is the coarse-graining along the pairing. -/
theorem syn_eq_synOf (w : (n → F) → Matrix (n → F) (n → F) ℂ) (v : n → F) :
    syn w v = synOf w (fun e => dotF e v) := rfl

/-- **Coarse-graining a level-set family again is the level-set family of the composite label.**
The level sets of `g ∘ φ` are the unions of the level sets of `φ` along the level sets of `g`, so
relabelling a coarse-grained eigenbasis measurement never leaves the family. -/
theorem sum_synOf {C D : Type*} [Fintype C] [DecidableEq C] [DecidableEq D]
    (w : (n → F) → Matrix (n → F) (n → F) ℂ) (φ : (n → F) → C) (g : C → D) (c : D) :
    ∑ o ∈ univ.filter fun o => g o = c, synOf w φ o = synOf w (fun e => g (φ e)) c := by
  classical
  have hmaps : ∀ e ∈ univ.filter fun e => g (φ e) = c, φ e ∈ univ.filter fun o => g o = c :=
    fun e he => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp he).2⟩
  have hfil : ∀ o ∈ univ.filter fun o => g o = c,
      (univ.filter fun e => g (φ e) = c).filter (fun e => φ e = o)
        = univ.filter fun e => φ e = o := by
    intro o ho
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun e _ => ?_
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (Finset.mem_filter.mp ho).2
  rw [show synOf w (fun e => g (φ e)) c
      = ∑ e ∈ univ.filter fun e => g (φ e) = c, proj w e from rfl,
    ← Finset.sum_fiberwise_of_maps_to hmaps (proj w)]
  exact Finset.sum_congr rfl fun o ho => by rw [synOf, ← hfil o ho]

/-- **The identity the expansion stage calls.** Averaging the family along the line `r ↦ r · v`
against the character of `a` gives the syndrome projector: the paper's
`E_r (-1)^{tr(ar)} \qp^W(r \cdot v) = \qp^W_{[\cdot v = a]}`. As with `eq_sum_proj`, the group law
is not used. -/
theorem sum_sgn_smul_line (v : n → F) (a : F) :
    (Fintype.card F : ℂ)⁻¹ • ∑ r : F, sgn (Algebra.trace (ZMod 2) F (a * r)) • w (r • v)
      = syn w v a := by
  classical
  have hcardF : (Fintype.card F : ℂ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this.ne'
  -- expand each operator on the line in the projectors, then exchange the two sums
  rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by
      rw [eq_sum_proj (w := w) (r • v), Finset.smul_sum,
        Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
          rw [smul_smul, ← sgn_add, trDot_smul, ← map_add, mul_comm a r, ← mul_add,
            dotF_comm v e]],
    Finset.sum_comm, Finset.smul_sum]
  -- each `e` contributes only when its syndrome is `a`
  rw [syn, ← Finset.sum_filter_add_sum_filter_not (univ : Finset (n → F))
    fun e => dotF e v = a]
  rw [show ∑ e ∈ {e ∈ (univ : Finset (n → F)) | ¬ dotF e v = a},
        (Fintype.card F : ℂ)⁻¹ • ∑ r : F, sgn (Algebra.trace (ZMod 2) F (r * (a + dotF e v)))
          • proj w e = 0 from
      Finset.sum_eq_zero fun e he => by
        rw [← Finset.sum_smul, sum_sgn_trMul (x := a + dotF e v) fun hh =>
          (Finset.mem_filter.mp he).2 (((add_eq_zero_iff a (dotF e v)).mp hh).symm),
          zero_smul, smul_zero], add_zero]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [show a + dotF e v = 0 from by
      rw [(Finset.mem_filter.mp he).2, add_self],
    ← Finset.sum_smul, sum_sgn_trMul_zero, smul_smul, inv_mul_cancel₀ hcardF, one_smul]

end Operators

end MIPRE.Weyl

end

end

/- MIPRE.Foundations.PerfectStrategy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Perfect strategies reject nothing on the support

Every completeness argument in the pipeline needs the same step: a strategy of value `1` does
not merely win on average, it assigns probability zero to each rejected answer pair at each
question pair the verifier actually asks. That step was used implicitly inside
`MIPRE.tracialValue_le_one` and nowhere available as a lemma; this file states it.

* `sum_re_tracial` — at a fixed question pair the outcome probabilities sum to one. This was a
  `have` inside `tracialValue_le_one`; it is the reason the value is at most one, and it is
  wanted on its own.
* `re_eq_zero_of_tracialValue_eq_one` — the characterization: if the value is `1` then
  `τ(M^x_a M^y_b) = 0` whenever `μ(x, y) > 0` and `(a, b)` is rejected.

Both are at the generic tracial level, so they serve synchronous and commuting strategies
alike; `SyncStrategy.re_eq_zero_of_value_eq_one` is the synchronous spelling, with the
normalized trace written out as `Tr(M^x_a M^y_b)/d`.
-/

namespace MIPRE

open Finset
open scoped ComplexOrder

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Module ℂ 𝒜]

omit [Fintype X] [DecidableEq A] in
/-- At a fixed question pair the outcome probabilities sum to one: `∑_{a,b} τ(M^x_a M^y_b) =
τ(1) = 1`. -/
theorem sum_re_tracial (τ : TracialState 𝒜) (P : ProjectiveMeasurement X A 𝒜) (x y : X) :
    ∑ a, ∑ b, (τ (P.M x a * P.M y b)).re = 1 := by
  have hsum : ∑ a, ∑ b, τ (P.M x a * P.M y b) = 1 := by
    have h1 : ∀ a, ∑ b, τ (P.M x a * P.M y b) = τ (P.M x a) := fun a => by
      rw [← map_sum, ← Finset.mul_sum, P.normalized, mul_one]
    simp_rw [h1]
    rw [← map_sum, P.normalized, τ.map_one]
  have := congrArg Complex.re hsum
  simpa [Complex.re_sum] using this

omit [Fintype X] [DecidableEq A] in
/-- The outcome probabilities are nonnegative. -/
theorem re_nonneg_tracial (τ : TracialState 𝒜) (P : ProjectiveMeasurement X A 𝒜)
    (x y : X) (a b : A) : 0 ≤ (τ (P.M x a * P.M y b)).re :=
  τ.re_nonneg_mul (P.selfAdjoint x a) (P.projective x a) (P.selfAdjoint y b) (P.projective y b)

omit [DecidableEq A] in
/-- Flattening the fourfold sum of a value into one sum over a product type. -/
theorem sum_flat (F : X → X → A → A → ℝ) :
    ∑ x, ∑ y, ∑ a, ∑ b, F x y a b
      = ∑ p : X × X × A × A, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp [Fintype.sum_prod_type]

/-- **A perfect strategy rejects nothing on the support.** If the value is `1` then every
rejected answer pair has probability zero at every question pair of positive weight. -/
theorem re_eq_zero_of_tracialValue_eq_one (G : SynchronousGame X A) (τ : TracialState 𝒜)
    (P : ProjectiveMeasurement X A 𝒜) (h : tracialValue G τ P = 1)
    {x y : X} (hxy : 0 < G.μ x y) {a b : A} (hD : G.D x y a b = false) :
    (τ (P.M x a * P.M y b)).re = 0 := by
  classical
  have hle : ∀ p ∈ (univ : Finset (X × X × A × A)),
      G.μ p.1 p.2.1 * (if G.D p.1 p.2.1 p.2.2.1 p.2.2.2 then 1 else 0) *
          (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re
        ≤ G.μ p.1 p.2.1 * (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re := by
    intro p _
    cases hDp : G.D p.1 p.2.1 p.2.2.1 p.2.2.2 with
    | false => simpa using mul_nonneg (G.μ_nonneg _ _) (re_nonneg_tracial τ P _ _ _ _)
    | true => simp
  have hsumf : ∑ p : X × X × A × A,
      G.μ p.1 p.2.1 * (if G.D p.1 p.2.1 p.2.2.1 p.2.2.2 then 1 else 0) *
        (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re = 1 := by
    rw [← sum_flat (fun x y a b => G.μ x y * (if G.D x y a b then 1 else 0) *
      (τ (P.M x a * P.M y b)).re)]
    exact h
  have hsumg : ∑ p : X × X × A × A,
      G.μ p.1 p.2.1 * (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re = 1 := by
    rw [← sum_flat (fun x y a b => G.μ x y * (τ (P.M x a * P.M y b)).re)]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_).trans G.μ_sum_one
    simp_rw [← Finset.mul_sum]
    rw [sum_re_tracial τ P x y, mul_one]
  have hp := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsumf, hsumg]) (x, y, a, b)
    (mem_univ _)
  rw [hD] at hp
  simp only [Bool.false_eq_true, if_false, mul_zero, zero_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left hxy.ne'

/-- The converse: if every rejected answer pair has probability zero at every question pair
of positive weight, the value is `1`. Completeness arguments go this way -- one builds a
strategy, checks it never produces a rejected outcome, and concludes. -/
theorem tracialValue_eq_one_of_re_eq_zero (G : SynchronousGame X A) (τ : TracialState 𝒜)
    (P : ProjectiveMeasurement X A 𝒜)
    (h : ∀ x y, 0 < G.μ x y → ∀ a b, G.D x y a b = false →
      (τ (P.M x a * P.M y b)).re = 0) :
    tracialValue G τ P = 1 := by
  classical
  have hterm : ∀ p : X × X × A × A,
      G.μ p.1 p.2.1 * (if G.D p.1 p.2.1 p.2.2.1 p.2.2.2 then 1 else 0) *
          (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re
        = G.μ p.1 p.2.1 * (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re := by
    intro p
    cases hD : G.D p.1 p.2.1 p.2.2.1 p.2.2.2 with
    | true => simp
    | false =>
        rcases (G.μ_nonneg p.1 p.2.1).lt_or_eq with hμ | hμ
        · rw [h _ _ hμ _ _ hD]; simp
        · rw [← hμ]; simp
  calc tracialValue G τ P
      = ∑ p : X × X × A × A, G.μ p.1 p.2.1 *
          (if G.D p.1 p.2.1 p.2.2.1 p.2.2.2 then 1 else 0) *
          (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re := by
        rw [← sum_flat (fun x y a b => G.μ x y * (if G.D x y a b then 1 else 0) *
          (τ (P.M x a * P.M y b)).re)]
        rfl
    _ = ∑ p : X × X × A × A, G.μ p.1 p.2.1 *
          (τ (P.M p.1 p.2.2.1 * P.M p.2.1 p.2.2.2)).re :=
        Finset.sum_congr rfl fun p _ => hterm p
    _ = 1 := by
        rw [← sum_flat (fun x y a b => G.μ x y * (τ (P.M x a * P.M y b)).re)]
        refine (Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => ?_).trans G.μ_sum_one
        simp_rw [← Finset.mul_sum]
        rw [sum_re_tracial τ P x y, mul_one]

namespace SyncStrategy

variable {G : SynchronousGame X A}

/-- `SyncStrategy.value` is the generic tracial value at the normalized trace, by definition.
Named so that the application below need not ask the unifier to see through `value`, which is
a `whnf` timeout when it does. -/
theorem value_eq_tracialValue (S : SyncStrategy G) :
    S.value = tracialValue G
      (normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) S.P := rfl

open scoped Matrix in
/-- The real part of the normalized trace, written out. Stated once because both the value-one
characterization and the faithfulness lemmas below need it. -/
theorem normalizedTrace_re (S : SyncStrategy G) (M : Matrix (Fin S.d) (Fin S.d) ℂ) :
    ((normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) M).re
      = M.trace.re / (S.d : ℝ) := by
  show ((Fintype.card (Fin S.d) : ℂ)⁻¹ * M.trace).re = _
  rw [Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, inv_mul_eq_div]

/-- The synchronous spelling: a value-`1` synchronous strategy has `Tr(M^x_a M^y_b) = 0` for
every rejected answer pair at every question pair of positive weight. -/
theorem re_eq_zero_of_value_eq_one (S : SyncStrategy G) (h : S.value = 1)
    {x y : X} (hxy : 0 < G.μ x y) {a b : A} (hD : G.D x y a b = false) :
    (S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ) = 0 := by
  have h' : tracialValue G
      (normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) S.P = 1 := by
    rw [← value_eq_tracialValue]; exact h
  rw [← normalizedTrace_re]
  exact re_eq_zero_of_tracialValue_eq_one G _ S.P h' hxy hD

/-! ## Faithfulness, and orthogonality of a projective measurement

The normalized trace on matrices is *faithful*, which the generic tracial level cannot see.
Two consequences that completeness arguments need at the operator level rather than the state
level, and which the paper uses without comment: a rejected outcome of a value-one strategy is
not merely improbable but the zero operator, and distinct outcomes at one question are exactly
orthogonal. -/

open scoped Matrix in
/-- A self-adjoint idempotent whose normalized trace vanishes is the zero operator. -/
theorem eq_zero_of_trace_re_eq_zero (S : SyncStrategy G) {M : Matrix (Fin S.d) (Fin S.d) ℂ}
    (hsa : star M = M) (hidem : M * M = M) (h : M.trace.re / (S.d : ℝ) = 0) : M = 0 := by
  have hd : (S.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.d_pos.ne'
  have hre : M.trace.re = 0 := (div_eq_zero_iff.mp h).resolve_right hd
  have him : M.trace.im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hsa]
  have htr : M.trace = 0 := Complex.ext hre him
  have hH : Mᴴ * M = M := by rw [← Matrix.star_eq_conjTranspose, hsa, hidem]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hH, htr])

open scoped Matrix in
/-- **Distinct outcomes of a projective measurement are orthogonal.** The tracial statement
`ProjectiveMeasurement.consistency` says the *probability* is zero; on matrices, faithfulness
of the trace upgrades that to the operator identity, which is what a commutation obligation at
a repeated question needs. -/
theorem orthogonal (S : SyncStrategy G) (x : X) {a b : A} (hab : a ≠ b) :
    S.P.M x a * S.P.M x b = 0 := by
  have hd : ((Fintype.card (Fin S.d) : ℂ))⁻¹ ≠ 0 := by
    simp [Fintype.card_fin, S.d_pos.ne']
  have hτ := ProjectiveMeasurement.consistency S.P
    (normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) x hab
  rw [normalizedTrace_apply] at hτ
  have htr : (S.P.M x a * S.P.M x b).trace = 0 := (mul_eq_zero.mp hτ).resolve_left hd
  -- `(M^x_b M^x_a)ᴴ (M^x_b M^x_a) = M^x_a M^x_b M^x_a`, whose trace is that of `M^x_a M^x_b`
  have hzero : S.P.M x b * S.P.M x a = 0 := by
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    have hH : (S.P.M x b * S.P.M x a)ᴴ * (S.P.M x b * S.P.M x a)
        = S.P.M x a * S.P.M x b * S.P.M x a := by
      rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
        ← Matrix.star_eq_conjTranspose, S.P.selfAdjoint, S.P.selfAdjoint]
      calc S.P.M x a * S.P.M x b * (S.P.M x b * S.P.M x a)
          = S.P.M x a * (S.P.M x b * S.P.M x b) * S.P.M x a := by noncomm_ring
        _ = S.P.M x a * S.P.M x b * S.P.M x a := by rw [S.P.projective]
    rw [hH]
    have e1 : S.P.M x a * S.P.M x b * S.P.M x a
        = S.P.M x a * (S.P.M x b * S.P.M x a) := by noncomm_ring
    have e2 : S.P.M x b * S.P.M x a * S.P.M x a = S.P.M x b * S.P.M x a := by
      rw [Matrix.mul_assoc, S.P.projective]
    rw [e1, Matrix.trace_mul_comm, e2, Matrix.trace_mul_comm, htr]
  have hconj : S.P.M x a * S.P.M x b = (S.P.M x b * S.P.M x a)ᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, S.P.selfAdjoint, S.P.selfAdjoint]
  rw [hconj, hzero, Matrix.conjTranspose_zero]

/-! ## The value through `MIPRE.ntr`

`MIPRE.ntr` is the real part of the normalized trace, the form in which the closeness calculus
of `MIPRE/Foundations/Closeness.lean` manipulates outcome probabilities. These four lemmas are
the bridge. -/

theorem normalizedTrace_re_eq_ntr (S : SyncStrategy G) (M : Matrix (Fin S.d) (Fin S.d) ℂ) :
    ((normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) M).re = ntr M := by
  rw [normalizedTrace_re, ntr_fin]

/-- Outcome probabilities are nonnegative. -/
theorem ntr_mul_nonneg (S : SyncStrategy G) (x y : X) (a b : A) :
    0 ≤ ntr (S.P.M x a * S.P.M y b) := by
  rw [← normalizedTrace_re_eq_ntr]
  exact re_nonneg_tracial _ S.P x y a b

/-- At a fixed question pair the outcome probabilities sum to one. -/
theorem sum_ntr_eq_one (S : SyncStrategy G) (x y : X) :
    ∑ a, ∑ b, ntr (S.P.M x a * S.P.M y b) = 1 := by
  simp only [← normalizedTrace_re_eq_ntr]
  exact sum_re_tracial _ S.P x y

theorem value_eq_ntr (S : SyncStrategy G) :
    S.value = ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ntr (S.P.M x a * S.P.M y b) := by
  rw [value_eq]
  simp only [ntr_fin]

/-! ## Pushing a measurement forward along a map of outcome sets

Soundness arguments need to *relabel* outcomes: to group the answers that fail a parse into
one distinguished outcome, or to read an oracle's pair-valued answer as one of its components.
A sum over a fibre is again a projection precisely because distinct outcomes are orthogonal,
which is `SyncStrategy.orthogonal` above and is unavailable at the generic tracial level. -/

/-- The projective measurement obtained by relabelling outcomes along `f`: the operator for
`a'` is the sum over the fibre of `f` above `a'`. -/
noncomputable def push (S : SyncStrategy G) {A' : Type*} [Fintype A'] [DecidableEq A']
    (f : A → A') : ProjectiveMeasurement X A' (Matrix (Fin S.d) (Fin S.d) ℂ) where
  M x a' := ∑ u ∈ univ.filter fun u => f u = a', S.P.M x u
  selfAdjoint x a' := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun u _ => S.P.selfAdjoint x u
  projective x a' := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    refine Finset.sum_eq_single_of_mem u hu ?_ |>.trans (S.P.projective x u)
    intro v _ hvu
    exact S.orthogonal x (Ne.symm hvu)
  normalized x := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => mem_univ (f u))]
    exact S.P.normalized x

@[simp] theorem push_apply (S : SyncStrategy G) {A' : Type*} [Fintype A'] [DecidableEq A']
    (f : A → A') (x : X) (a' : A') :
    (S.push f).M x a' = ∑ u ∈ univ.filter fun u => f u = a', S.P.M x u := rfl

end SyncStrategy

end MIPRE

end


