-- Prove2me | Definitions.hex_c8.hex_33.Def_NCTBatch072
-- name    : NCTBatch072
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:25.222096+00:00
-- url     : https://prove2.me/theorems/c833a3ae-81d7-5776-8a8c-2fb403ebe3e8
-- title:
--   Fourier analysis and ancillas for approximate linearity
-- statement:
--   Parseval identities quantify the discrepancy between a test measurement and its Fourier representation. Adding an auxiliary register and interchanging the players allow approximate linearity to be converted to exact linearity on an extended model.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Linearity.lean
--   Companion modules in the same revision include MIPRE.Foundations.Parseval, MIPRE.Foundations.AncillaModel, MIPRE.Foundations.Swap.

import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_f7.hex_3b.Def_NCTBatch062
import Definitions.hex_f3.hex_79.Def_NCTBatch054

/- MIPRE.Foundations.Parseval -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Parseval for the character transform

The combining stage of the Pauli appendix moves between two descriptions of the same data: an
`F_q`-valued measurement `{P_a}` and its **binary observables**
`O^r = sum_a (-1)^{tr(ar)} P_a`, one for each `r in F_q`. The two are Fourier transforms of each
other, and what the estimates need is that the transform is an **isometry**: a bound on the
observables, averaged over `r`, is a bound on the measurement elements, summed over `a`, and
conversely.

This file is that dictionary, for vectors and for families of matrices applied to a state:

* `fourierVec` is the transform of a family of vectors indexed by `V = F_q^n`, against the
  characters of the trace form, and `sum_norm_fourierVec_sq` is Parseval --- an identity, not an
  estimate;
* `trObs` is the observable of an `F_q`-indexed family at a parameter `r`, `trObs_fourier` inverts
  it, and `sum_stateSqNorm_eq_avg_trObs` is Parseval in the form the appendix uses: the sum over
  outcomes of the squared state-norms of the elements is the average over `r` of the squared
  state-norms of the observables.

The one-field character orthogonality it all rests on is `MIPRE.Weyl.sum_sgn_trMul`.
-/

noncomputable section

namespace MIPRE

open Finset Matrix MIPRE.Weyl
open scoped Kronecker

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {N : Type*} [Fintype N] [DecidableEq N]

set_option linter.unusedSectionVars false

/-! ## The transform of a family of vectors -/

/-- **The character transform** of a family of vectors indexed by `V = F_q^n`. -/
def fourierVec (T : (n → F) → (N → ℂ)) (e : n → F) : N → ℂ :=
  (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, sgn (trDot a e) • T a

/-- The unnormalized transform: the same sum without the `1/|V|`. -/
def fourierVecRaw (T : (n → F) → (N → ℂ)) (e : n → F) : N → ℂ :=
  ∑ a : n → F, sgn (trDot a e) • T a

theorem fourierVec_eq_smul (T : (n → F) → (N → ℂ)) (e : n → F) :
    fourierVec T e = (Fintype.card (n → F) : ℂ)⁻¹ • fourierVecRaw T e := rfl

/-- **The character sum, on the sesquilinear form.** Only the diagonal survives. -/
theorem sum_dotProduct_fourierVecRaw (T : (n → F) → (N → ℂ)) :
    ∑ e : n → F, star (fourierVecRaw T e) ⬝ᵥ fourierVecRaw T e
      = (Fintype.card (n → F) : ℂ) * ∑ a : n → F, star (T a) ⬝ᵥ T a := by
  classical
  have hterm : ∀ e : n → F, star (fourierVecRaw T e) ⬝ᵥ fourierVecRaw T e
      = ∑ a : n → F, ∑ b : n → F, sgn (trDot (a + b) e) * (star (T a) ⬝ᵥ T b) := by
    intro e
    rw [fourierVecRaw, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, star_sgn, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, trDot_add_left, sgn_add, mul_assoc]
  rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => hterm e]
  rw [show (∑ e : n → F, ∑ a : n → F, ∑ b : n → F,
        sgn (trDot (a + b) e) * (star (T a) ⬝ᵥ T b))
      = ∑ a : n → F, ∑ b : n → F,
          (∑ e : n → F, sgn (trDot (a + b) e)) * (star (T a) ⬝ᵥ T b) from by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]]
  have hinner : ∀ a : n → F, (∑ b : n → F, (∑ e : n → F, sgn (trDot (a + b) e))
        * (star (T a) ⬝ᵥ T b))
      = (Fintype.card (n → F) : ℂ) * (star (T a) ⬝ᵥ T a) := by
    intro a
    refine (Finset.sum_eq_single_of_mem a (mem_univ a) fun b _ hb => ?_).trans ?_
    · have hne : a + b ≠ 0 := fun h => hb ((add_eq_zero_iff_vec a b).mp h).symm
      rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [trDot_comm],
        sum_sgn_trDot hne, zero_mul]
    · congr 1
      rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
          rw [add_self_vec, trDot_zero_left, sgn_zero],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => hinner a, ← Finset.mul_sum]

/-- The sesquilinear form of a vector with itself is its squared norm, as a complex number. -/
theorem dotProduct_star_self (v : N → ℂ) : star v ⬝ᵥ v = ((‖evec v‖ ^ 2 : ℝ) : ℂ) := by
  have hentry : ∀ i : N, star v i * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have hsq : ‖evec v‖ ^ 2 = ∑ i : N, ‖v i‖ ^ 2 := by
    rw [norm_evec_sq, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hentry i, Complex.ofReal_re]
  rw [dotProduct, hsq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => hentry i

/-- **Parseval for the character transform.** The transform is an isometry up to the
normalization: the sum of the squared norms of the transform is the *average* of the squared
norms of the family. No hypothesis on the family at all. -/
theorem sum_norm_fourierVecRaw_sq (T : (n → F) → (N → ℂ)) :
    ∑ e : n → F, ‖evec (fourierVecRaw T e)‖ ^ 2
      = (Fintype.card (n → F) : ℝ) * ∑ a : n → F, ‖evec (T a)‖ ^ 2 := by
  have h1 : (∑ e : n → F, star (fourierVecRaw T e) ⬝ᵥ fourierVecRaw T e)
      = ((∑ e : n → F, ‖evec (fourierVecRaw T e)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun e _ => dotProduct_star_self _
  have h2 : (∑ a : n → F, star (T a) ⬝ᵥ T a)
      = ((∑ a : n → F, ‖evec (T a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => dotProduct_star_self _
  have h3 := sum_dotProduct_fourierVecRaw T
  rw [h1, h2] at h3
  exact_mod_cast h3

theorem sum_norm_fourierVec_sq (T : (n → F) → (N → ℂ)) :
    ∑ e : n → F, ‖evec (fourierVec T e)‖ ^ 2
      = (Fintype.card (n → F) : ℝ)⁻¹ * ∑ a : n → F, ‖evec (T a)‖ ^ 2 := by
  classical
  have hNR : (Fintype.card (n → F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := n → F)).ne'
  have hraw := sum_norm_fourierVecRaw_sq T
  have hscale : ∀ e : n → F, ‖evec (fourierVec T e)‖ ^ 2
      = ((Fintype.card (n → F) : ℝ)⁻¹ * (Fintype.card (n → F) : ℝ)⁻¹)
        * ‖evec (fourierVecRaw T e)‖ ^ 2 := by
    intro e
    rw [fourierVec_eq_smul, show evec ((Fintype.card (n → F) : ℂ)⁻¹ • fourierVecRaw T e)
        = (Fintype.card (n → F) : ℂ)⁻¹ • evec (fourierVecRaw T e) from rfl,
      norm_smul, mul_pow, norm_inv, Complex.norm_natCast]
    ring
  rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => hscale e, ← Finset.mul_sum, hraw]
  field_simp

/-! ## The one-field transform, and its inverse

The appendix's other direction: an `F_q`-valued family `P` has binary observables
`O^r = sum_a (-1)^{tr(ar)} P_a`, and `P` is recovered from `O` by the same transform, averaged.
-/

/-- The binary observable of an `F_q`-indexed family of operators at the probe `r`. -/
def trObs (P : F → Matrix N N ℂ) (r : F) : Matrix N N ℂ :=
  ∑ a : F, sgn (Algebra.trace (ZMod 2) F (a * r)) • P a

/-- The transform back: the `a`-th element recovered from the observables. -/
def trFourier (A : F → Matrix N N ℂ) (a : F) : Matrix N N ℂ :=
  (Fintype.card F : ℂ)⁻¹ • ∑ r : F, sgn (Algebra.trace (ZMod 2) F (a * r)) • A r

/-- **Fourier inversion over one copy of the field.** -/
theorem trFourier_trObs (P : F → Matrix N N ℂ) (a : F) : trFourier (trObs P) a = P a := by
  classical
  have hcard : (Fintype.card F : ℂ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this.ne'
  have hswap : (∑ r : F, sgn (Algebra.trace (ZMod 2) F (a * r)) • trObs P r)
      = ∑ b : F, (∑ r : F, sgn (Algebra.trace (ZMod 2) F (r * (a + b)))) • P b := by
    rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by
        rw [trObs, Finset.smul_sum,
          Finset.sum_congr rfl fun b (_ : b ∈ univ) => by
            rw [smul_smul, ← sgn_add, ← map_add, ← add_mul, mul_comm (a + b) r]],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_smul]
  rw [trFourier, hswap, Finset.sum_eq_single_of_mem a (mem_univ a) fun b _ hb => ?_]
  · rw [add_self, sum_sgn_trMul_zero, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · rw [sum_sgn_trMul (x := a + b) fun h => hb ((add_eq_zero_iff a b).mp h).symm, zero_smul]

/-! ## Coarse-grainings and the transform

A measurement is usually presented as a POVM whose outcomes are then *read* by a function; the
transform has to see through that reading. Both lemmas below are the same regrouping of a sum
along the fibres of the reading. -/

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {dA : Type*} [Fintype dA] [DecidableEq dA]

/-- **The one-field transform sees through a coarse-graining.** -/
theorem trObs_map (P : POVM A dA) (f : A → F) (r : F) :
    trObs (fun a : F => (((P.map f).mats a).val)) r
      = ∑ x : A, sgn (Algebra.trace (ZMod 2) F (f x * r)) • ((P.mats x).val) := by
  classical
  have hsplit : ∀ a : F, (((P.map f).mats a).val)
      = ∑ x ∈ univ.filter fun x => f x = a, ((P.mats x).val) := fun a =>
    AddSubmonoidClass.coe_finsetSum _ _
  rw [trObs, ← Finset.sum_fiberwise (univ : Finset A) f
    fun x => sgn (Algebra.trace (ZMod 2) F (f x * r)) • ((P.mats x).val)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsplit, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-! ## The two-field transform of a product

The combined measurement is indexed by a *pair* `(a, b)`, and the family it transforms is a
product of one operator depending on `r` and one depending on `s`. The transform factorizes,
which is why the combined measurement is the product of the two marginals whenever the two
commute. -/

/-- The pair `(r, s)` as a vector of `F_q^2`. -/
def pairVec (r s : F) : Fin 2 → F := fun i => if i = 0 then r else s

@[simp] theorem pairVec_zero (r s : F) : pairVec r s 0 = r := if_pos rfl

@[simp] theorem pairVec_one (r s : F) : pairVec r s 1 = s := by
  rw [pairVec, if_neg (by decide : (1 : Fin 2) ≠ 0)]

theorem trDot_pairVec (r s a b : F) :
    trDot (pairVec r s) (pairVec a b) = Algebra.trace (ZMod 2) F (a * r)
      + Algebra.trace (ZMod 2) F (b * s) := by
  rw [trDot, show (∑ l : Fin 2, pairVec r s l * pairVec a b l) = r * a + s * b from by
      rw [Fin.sum_univ_two, pairVec_zero, pairVec_zero, pairVec_one, pairVec_one],
    map_add, mul_comm r a, mul_comm s b]

theorem sum_pairVec {M : Type*} [AddCommMonoid M] (f : (Fin 2 → F) → M) :
    ∑ v : Fin 2 → F, f v = ∑ r : F, ∑ s : F, f (pairVec r s) := by
  classical
  have hv : ∀ v : Fin 2 → F, v = pairVec (v 0) (v 1) := by
    intro v
    funext i
    fin_cases i <;> simp [pairVec]
  rw [show (∑ r : F, ∑ s : F, f (pairVec r s)) = ∑ p : F × F, f (pairVec p.1 p.2) from
    (Fintype.sum_prod_type (fun p : F × F => f (pairVec p.1 p.2))).symm]
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => F) _ _ fun v => congrArg f (hv v)

/-- A sum over pairs is a sum over `F_q^2`. -/
theorem sum_prod_eq_sum_pairVec {M : Type*} [AddCommMonoid M] (f : F → F → M) :
    ∑ p : F × F, f p.1 p.2 = ∑ v : Fin 2 → F, f (v 0) (v 1) := by
  classical
  rw [Fintype.sum_prod_type (fun p : F × F => f p.1 p.2),
    sum_pairVec (fun v : Fin 2 → F => f (v 0) (v 1))]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    rw [pairVec_zero, pairVec_one]

/-! ## Parseval over one copy of the field, and over two

The combining stage coarse-grains an `F_q x F_q`-valued measurement by the linear form
`(a, b) |-> alpha a + beta b`, and the fibres have `q` elements -- so a per-fibre triangle
inequality would cost a factor `q`. Parseval is what avoids that, and it is needed in three
shapes: over `F_q` (to turn the sum over fibres into an average over one probe), over
`F_q x F_q` (to turn that average back into a sum over outcome pairs), and the cancellation of
the zero probe.
-/

/-- The unnormalized character transform of a family of vectors indexed by `F_q` itself. -/
def trVecRaw (T : F → (N → ℂ)) (r : F) : N → ℂ :=
  ∑ c : F, sgn (Algebra.trace (ZMod 2) F (c * r)) • T c

theorem sum_dotProduct_trVecRaw (T : F → (N → ℂ)) :
    ∑ r : F, star (trVecRaw T r) ⬝ᵥ trVecRaw T r
      = (Fintype.card F : ℂ) * ∑ c : F, star (T c) ⬝ᵥ T c := by
  classical
  have hterm : ∀ r : F, star (trVecRaw T r) ⬝ᵥ trVecRaw T r
      = ∑ a : F, ∑ b : F,
          sgn (Algebra.trace (ZMod 2) F ((a + b) * r)) * (star (T a) ⬝ᵥ T b) := by
    intro r
    rw [trVecRaw, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, star_sgn, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      add_mul, map_add, sgn_add, mul_assoc]
  rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => hterm r]
  rw [show (∑ r : F, ∑ a : F, ∑ b : F,
        sgn (Algebra.trace (ZMod 2) F ((a + b) * r)) * (star (T a) ⬝ᵥ T b))
      = ∑ a : F, ∑ b : F,
          (∑ r : F, sgn (Algebra.trace (ZMod 2) F ((a + b) * r))) * (star (T a) ⬝ᵥ T b) from by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]]
  have hchar : ∀ a b : F, a ≠ b →
      (∑ r : F, sgn (Algebra.trace (ZMod 2) F ((a + b) * r))) = 0 := by
    intro a b hab
    have hne : a + b ≠ 0 := by
      intro h
      exact hab (by
        have h2 : b + b = 0 := by
          rw [← two_mul, MIPRE.Weyl.two_eq_zero, zero_mul]
        calc a = a + (b + b) := by rw [h2, add_zero]
          _ = (a + b) + b := by ring
          _ = b := by rw [h, zero_add])
    rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by rw [mul_comm (a + b) r]]
    exact MIPRE.Weyl.sum_sgn_trMul hne
  have hinner : ∀ a : F, (∑ b : F, (∑ r : F, sgn (Algebra.trace (ZMod 2) F ((a + b) * r)))
        * (star (T a) ⬝ᵥ T b))
      = (Fintype.card F : ℂ) * (star (T a) ⬝ᵥ T a) := by
    intro a
    refine (Finset.sum_eq_single_of_mem a (mem_univ a) fun b _ hb => ?_).trans ?_
    · rw [hchar a b (Ne.symm hb), zero_mul]
    · congr 1
      have h2 : a + a = 0 := by rw [← two_mul, MIPRE.Weyl.two_eq_zero, zero_mul]
      rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by
          rw [h2, zero_mul, map_zero, sgn_zero],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => hinner a, ← Finset.mul_sum]

/-- **Parseval over one copy of the field.** -/
theorem sum_norm_trVecRaw_sq (T : F → (N → ℂ)) :
    ∑ r : F, ‖evec (trVecRaw T r)‖ ^ 2 = (Fintype.card F : ℝ) * ∑ c : F, ‖evec (T c)‖ ^ 2 := by
  have h1 : (∑ r : F, star (trVecRaw T r) ⬝ᵥ trVecRaw T r)
      = ((∑ r : F, ‖evec (trVecRaw T r)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ => dotProduct_star_self _
  have h2 : (∑ c : F, star (T c) ⬝ᵥ T c) = ((∑ c : F, ‖evec (T c)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => dotProduct_star_self _
  have h3 := sum_dotProduct_trVecRaw T
  rw [h1, h2] at h3
  exact_mod_cast h3

/-- **Parseval over two copies of the field**, in the product-indexed shape the combining stage
uses. -/
theorem sum_norm_char_two_sq (T : F × F → (N → ℂ)) :
    ∑ q : F × F, ‖evec (∑ p : F × F,
        sgn (Algebra.trace (ZMod 2) F (q.1 * p.1)
          + Algebra.trace (ZMod 2) F (q.2 * p.2)) • T p)‖ ^ 2
      = ((Fintype.card F : ℝ) * (Fintype.card F : ℝ)) * ∑ p : F × F, ‖evec (T p)‖ ^ 2 := by
  classical
  have hcard : (Fintype.card (Fin 2 → F) : ℝ) = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hraw := sum_norm_fourierVecRaw_sq (T := fun v : Fin 2 → F => T (v 0, v 1))
  rw [hcard] at hraw
  have hrhs : (∑ p : F × F, ‖evec (T p)‖ ^ 2) = ∑ a : Fin 2 → F, ‖evec (T (a 0, a 1))‖ ^ 2 :=
    sum_prod_eq_sum_pairVec fun a b => ‖evec (T (a, b))‖ ^ 2
  have hlhs : (∑ q : F × F, ‖evec (∑ p : F × F,
        sgn (Algebra.trace (ZMod 2) F (q.1 * p.1)
          + Algebra.trace (ZMod 2) F (q.2 * p.2)) • T p)‖ ^ 2)
      = ∑ e : Fin 2 → F, ‖evec (fourierVecRaw (fun v : Fin 2 → F => T (v 0, v 1)) e)‖ ^ 2 := by
    refine (sum_prod_eq_sum_pairVec fun a b => ‖evec (∑ p : F × F,
        sgn (Algebra.trace (ZMod 2) F (a * p.1)
          + Algebra.trace (ZMod 2) F (b * p.2)) • T p)‖ ^ 2).trans ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg (fun w : N → ℂ => ‖evec w‖ ^ 2) ?_
    show (∑ p : F × F, sgn (Algebra.trace (ZMod 2) F (e 0 * p.1)
        + Algebra.trace (ZMod 2) F (e 1 * p.2)) • T p)
      = ∑ a : Fin 2 → F, sgn (trDot a e) • T (a 0, a 1)
    refine (sum_prod_eq_sum_pairVec fun a b =>
      sgn (Algebra.trace (ZMod 2) F (e 0 * a)
        + Algebra.trace (ZMod 2) F (e 1 * b)) • T (a, b)).trans ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    rw [show trDot v e = Algebra.trace (ZMod 2) F (e 0 * v 0)
        + Algebra.trace (ZMod 2) F (e 1 * v 1) from by
      rw [show v = pairVec (v 0) (v 1) from by funext i; fin_cases i <;> simp [pairVec],
        show e = pairVec (e 0) (e 1) from by funext i; fin_cases i <;> simp [pairVec],
        trDot_pairVec, pairVec_zero, pairVec_one, pairVec_zero, pairVec_one]]
  rw [hlhs, hrhs, hraw]

/-! ## Coarse-graining by a linear form -/

/-- **Parseval for a coarse-graining by a linear form.** A family of vectors indexed by
`F_q x F_q` that *sums to zero* has, on average over `(alpha, beta)` uniform, fibre sums under
`(a, b) |-> alpha a + beta b` whose total squared norm is `1 - 1/q` times the family's own. In
particular it is at most the family's: the fibres have `q` elements, and a per-fibre triangle
inequality would cost exactly that factor, which this avoids.

The zero-sum hypothesis is what kills the `r = 0` character; without it the statement is false
(take `U` supported on one point). -/
theorem sum_avg_norm_fibre_sq (U : F × F → (N → ℂ)) (hU : ∑ p : F × F, U p = 0) :
    ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
        ∑ c : F, ‖evec (∑ p ∈ univ.filter fun p : F × F =>
          ab.1 * p.1 + ab.2 * p.2 = c, U p)‖ ^ 2
      = (1 - (Fintype.card F : ℝ)⁻¹) * ∑ p : F × F, ‖evec (U p)‖ ^ 2 := by
  classical
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set G : F × F → (N → ℂ) := fun st => ∑ p : F × F,
    sgn (Algebra.trace (ZMod 2) F (st.1 * p.1)
      + Algebra.trace (ZMod 2) F (st.2 * p.2)) • U p with hG
  -- the family's own total, which every term reduces to
  set S : ℝ := ∑ p : F × F, ‖evec (U p)‖ ^ 2 with hS
  -- **step 1**: the fibre sums are a character average, for each fixed `(alpha, beta)`
  have hstep1 : ∀ ab : F × F,
      (∑ c : F, ‖evec (∑ p ∈ univ.filter fun p : F × F =>
          ab.1 * p.1 + ab.2 * p.2 = c, U p)‖ ^ 2)
        = (Fintype.card F : ℝ)⁻¹ * ∑ r : F, ‖evec (G (r * ab.1, r * ab.2))‖ ^ 2 := by
    intro ab
    have hraw : ∀ r : F,
        trVecRaw (fun c : F => ∑ p ∈ univ.filter fun p : F × F =>
            ab.1 * p.1 + ab.2 * p.2 = c, U p) r
          = G (r * ab.1, r * ab.2) := by
      intro r
      rw [trVecRaw, hG]
      refine (Finset.sum_congr rfl fun c (_ : c ∈ univ) => ?_).trans
        (Finset.sum_fiberwise (univ : Finset (F × F))
          (fun p : F × F => ab.1 * p.1 + ab.2 * p.2)
          (fun p : F × F => sgn (Algebra.trace (ZMod 2) F ((r * ab.1) * p.1)
            + Algebra.trace (ZMod 2) F ((r * ab.2) * p.2)) • U p))
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← (Finset.mem_filter.mp hp).2,
        show Algebra.trace (ZMod 2) F ((r * ab.1) * p.1)
            + Algebra.trace (ZMod 2) F ((r * ab.2) * p.2)
          = Algebra.trace (ZMod 2) F ((ab.1 * p.1 + ab.2 * p.2) * r) from by
          rw [← map_add]
          congr 1
          ring]
    have hT := sum_norm_trVecRaw_sq
      (T := fun c : F => ∑ p ∈ univ.filter fun p : F × F =>
        ab.1 * p.1 + ab.2 * p.2 = c, U p)
    rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by rw [hraw r]] at hT
    rw [hT]
    field_simp
  rw [Finset.sum_congr rfl fun ab (_ : ab ∈ univ) => by rw [hstep1 ab]]
  -- **step 2**: swap the two averages
  have hswap : (∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
        ((Fintype.card F : ℝ)⁻¹ * ∑ r : F, ‖evec (G (r * ab.1, r * ab.2))‖ ^ 2))
      = ∑ r : F, (Fintype.card F : ℝ)⁻¹ *
          (((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
            ∑ ab : F × F, ‖evec (G (r * ab.1, r * ab.2))‖ ^ 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ab _ => by ring
  rw [hswap]
  -- **step 3**: each nonzero character contributes the family's total; the zero one nothing
  have hterm : ∀ r : F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
      (∑ ab : F × F, ‖evec (G (r * ab.1, r * ab.2))‖ ^ 2) = if r = 0 then 0 else S := by
    intro r
    by_cases hr : r = 0
    · subst hr
      rw [if_pos rfl]
      have hzero : ∀ ab : F × F, G ((0 : F) * ab.1, (0 : F) * ab.2) = 0 := by
        intro ab
        rw [hG]
        show (∑ p : F × F, sgn (Algebra.trace (ZMod 2) F ((0 : F) * ab.1 * p.1)
          + Algebra.trace (ZMod 2) F ((0 : F) * ab.2 * p.2)) • U p) = 0
        rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => by
          rw [zero_mul, zero_mul, zero_mul, zero_mul, map_zero, add_zero, sgn_zero, one_smul]]
        exact hU
      rw [Finset.sum_congr rfl fun ab (_ : ab ∈ univ) => by rw [hzero ab], evec_zero]
      simp
    · rw [if_neg hr]
      have hbij : (∑ ab : F × F, ‖evec (G (r * ab.1, r * ab.2))‖ ^ 2)
          = ∑ st : F × F, ‖evec (G (st.1, st.2))‖ ^ 2 := by
        refine Fintype.sum_equiv
          ((Equiv.mulLeft₀ r hr).prodCongr (Equiv.mulLeft₀ r hr)) _ _ fun ab => ?_
        rfl
      rw [hbij, hG]
      rw [show (∑ st : F × F, ‖evec ((fun st : F × F => ∑ p : F × F,
            sgn (Algebra.trace (ZMod 2) F (st.1 * p.1)
              + Algebra.trace (ZMod 2) F (st.2 * p.2)) • U p) (st.1, st.2))‖ ^ 2)
          = ∑ q : F × F, ‖evec (∑ p : F × F,
              sgn (Algebra.trace (ZMod 2) F (q.1 * p.1)
                + Algebra.trace (ZMod 2) F (q.2 * p.2)) • U p)‖ ^ 2 from rfl,
        sum_norm_char_two_sq, hS]
      field_simp
  rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => by rw [hterm r], ← Finset.mul_sum]
  have h1 : (∑ _r : F, if _r = 0 then (0 : ℝ) else S) = (Fintype.card F : ℝ) * S - S := by
    have h2 : ∀ r : F, (if r = 0 then (0 : ℝ) else S) = S - (if r = 0 then S else 0) := by
      intro r
      by_cases h : r = 0 <;> simp [h]
    rw [Finset.sum_congr rfl fun r (_ : r ∈ univ) => h2 r, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  rw [h1]
  field_simp

end MIPRE

end

end

/- MIPRE.Foundations.AncillaModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The ancilla extension of a bipartite model

A finite ancilla adjoined to a bipartite model: a register `α` for the first player and a
register `β` for the second, in a joint state `e : α × β → ℂ`. The Hilbert space becomes
`H ⊗ ℂ^{α × β}`, the `ℓ²` sum `OperatorMatrix.Ampl (α × β) H` of `ι → H` of Phase 1(a); the first
player's algebra becomes the `α × α` matrices over `𝒜`, acting as `X ⊗ 1_β`, and the second's the
`β × β` matrices over `ℬ`, acting as `1_α ⊗ Y` (`BipartiteModel.expand`). These are the finite
ancillas of `planning/mipco-track.md` §5, and the expanded state of the Pauli appendix
(`def:expanded-state`) in any model.

An element `X` of a player's algebra tensored with a matrix `P` of scalars on the register is the
matrix `smulKron X P` with entries `P a b • X`. Three facts carry every use of the construction.

* **The Born probability of a measurement of product form factorizes** into the model's and the
  ancilla's (`bornProb_expand_smulKron`), as soon as the ancilla's two operators are positive,
  which makes the ancilla's quadratic form real.
* So an operator with an **inert ancilla**, `X ⊗ 1`, has the state norm it had before the
  expansion, scaled by the norm of `e` (`stateSqNorm_expand_smulKron_one`); and the norm of the
  state is the product of the norms (`norm_expand_state`).
* A product of projective measurements is projective (`IsPVMIn.smulKron`).

The matrix expanded state `expVec` of `MIPRE/Foundations/Expanded.lean` is this construction at
the tensor-product model, through the bridge `bornProb_expVec_eq` there.
-/

noncomputable section

namespace MIPRE

open scoped InnerProductSpace Kronecker ComplexOrder
open Matrix OperatorMatrix

/-! ## An element tensored with a matrix of scalars -/

section SmulKron

variable {R α : Type*} [Ring R] [Algebra ℂ R]

/-- `X ⊗ P` as an `α × α` matrix over `R`: the entry `(a, b)` is `P a b • X`. -/
def smulKron (X : R) (P : Matrix α α ℂ) : Matrix α α R := P.map (· • X)

@[simp]
theorem smulKron_apply (X : R) (P : Matrix α α ℂ) (a b : α) : smulKron X P a b = P a b • X :=
  rfl

theorem smulKron_zero_left (P : Matrix α α ℂ) : smulKron (0 : R) P = 0 := by
  ext a b
  simp

theorem smulKron_zero_right (X : R) : smulKron X (0 : Matrix α α ℂ) = 0 := by
  ext a b
  simp

theorem smulKron_sum_left {ι : Type*} (s : Finset ι) (X : ι → R) (P : Matrix α α ℂ) :
    smulKron (∑ i ∈ s, X i) P = ∑ i ∈ s, smulKron (X i) P := by
  ext a b
  simp only [smulKron_apply, Finset.smul_sum, Matrix.sum_apply]

theorem smulKron_sum_right {ι : Type*} (X : R) (s : Finset ι) (P : ι → Matrix α α ℂ) :
    smulKron X (∑ i ∈ s, P i) = ∑ i ∈ s, smulKron X (P i) := by
  ext a b
  simp only [smulKron_apply, Matrix.sum_apply, Finset.sum_smul]

/-- The adjoint of `X ⊗ P` is `X* ⊗ P*`. -/
theorem star_smulKron [StarRing R] [StarModule ℂ R] (X : R) (P : Matrix α α ℂ) :
    star (smulKron X P) = smulKron (star X) Pᴴ := by
  ext a b
  simp only [star_apply, smulKron_apply, conjTranspose_apply, star_smul]

theorem smulKron_mul [Fintype α] (X Y : R) (P Q : Matrix α α ℂ) :
    smulKron X P * smulKron Y Q = smulKron (X * Y) (P * Q) := by
  ext a b
  simp only [smulKron_apply, mul_apply, smul_mul_smul_comm, Finset.sum_smul]

theorem smulKron_add_left (X Y : R) (P : Matrix α α ℂ) :
    smulKron (X + Y) P = smulKron X P + smulKron Y P := by
  ext a b
  simp only [smulKron_apply, Matrix.add_apply, smul_add]

theorem smulKron_sub_left (X Y : R) (P : Matrix α α ℂ) :
    smulKron X P - smulKron Y P = smulKron (X - Y) P := by
  ext a b
  simp only [smulKron_apply, Matrix.sub_apply, smul_sub]

theorem smulKron_add_right (X : R) (P Q : Matrix α α ℂ) :
    smulKron X (P + Q) = smulKron X P + smulKron X Q := by
  ext a b
  simp only [smulKron_apply, Matrix.add_apply, add_smul]

theorem smulKron_smul_right (X : R) (c : ℂ) (P : Matrix α α ℂ) :
    smulKron X (c • P) = c • smulKron X P := by
  ext a b
  simp only [smulKron_apply, Matrix.smul_apply, smul_eq_mul, mul_smul]

variable [DecidableEq α]

theorem smulKron_one_one : smulKron (1 : R) (1 : Matrix α α ℂ) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp
  · simp [one_apply_ne h]

/-- The adjoint of `X ⊗ 1` is `X* ⊗ 1`, in any `⋆`-ring. -/
theorem star_smulKron_one [StarRing R] (X : R) :
    star (smulKron X (1 : Matrix α α ℂ)) = smulKron (star X) 1 := by
  ext a b
  rw [star_apply, smulKron_apply, smulKron_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [one_apply_ne h, one_apply_ne (Ne.symm h)]

variable [Fintype α]

omit [DecidableEq α] in
/-- **A nonnegative element times a projection of the register is nonnegative**, in the order of
the matrices over a proper ordered `⋆`-ring (`MIPRE.MatrixStar.instPartialOrderStar`):
`z⋆ z ⊗ P = (z ⊗ P)⋆ (z ⊗ P)` when `Pᴴ P = P`. -/
theorem smulKron_nonneg_of_proj [StarRing R] [StarModule ℂ R] [PartialOrder R]
    [StarOrderedRing R] [StarProper R] {X : R} (hX : 0 ≤ X) {P : Matrix α α ℂ}
    (hP : Pᴴ * P = P) : 0 ≤ smulKron X P := by
  rw [StarOrderedRing.nonneg_iff] at hX
  induction hX using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    have h : smulKron (star z * z) P = star (smulKron z P) * smulKron z P := by
      rw [star_smulKron, smulKron_mul, hP]
    rw [h]
    exact star_mul_self_nonneg _
  | zero => rw [smulKron_zero_left]
  | add x y _ _ hx hy => rw [smulKron_add_left]; exact add_nonneg hx hy

/-- **A product of projective measurements is projective**: the first in `R`, the second of
scalar matrices on the register. -/
theorem IsPVMIn.smulKron [StarRing R] [StarModule ℂ R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → R} {Q : κ → Matrix α α ℂ} (hP : IsPVMIn P) (hQ : IsPVMIn Q) :
    IsPVMIn (fun p : ι × κ => MIPRE.smulKron (P p.1) (Q p.2)) where
  star_eq p := by
    rw [star_smulKron, hP.star_eq, ← star_eq_conjTranspose, hQ.star_eq]
  idem p := by
    rw [smulKron_mul, hP.idem, hQ.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← smulKron_sum_right, hQ.sum_eq_one, ← smulKron_sum_left, hP.sum_eq_one,
      smulKron_one_one]
  orthogonal {p q} hpq := by
    rw [smulKron_mul]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      rw [hQ.orthogonal h2, smulKron_zero_right]
    · rw [hP.orthogonal h1, smulKron_zero_left]

/-- **A projective measurement of the register is projective in the matrices over `R`**, as
`P ↦ 1 ⊗ P`. -/
theorem IsPVMIn.smulKron_one [StarRing R] [StarModule ℂ R] {ι : Type*} [Fintype ι]
    {P : ι → Matrix α α ℂ} (hP : IsPVMIn P) : IsPVMIn fun i => MIPRE.smulKron (1 : R) (P i) where
  star_eq i := by rw [star_smulKron, star_one, ← star_eq_conjTranspose, hP.star_eq]
  idem i := by rw [smulKron_mul, one_mul, hP.idem]
  sum_eq_one := by rw [← smulKron_sum_right, hP.sum_eq_one, smulKron_one_one]
  orthogonal hij := by rw [smulKron_mul, hP.orthogonal hij, smulKron_zero_right]

end SmulKron

/-! ## The two registers of a pair -/

section Lift

variable {R α β : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The first register's matrices acting on the pair of registers, `X ↦ X ⊗ 1_β`. -/
def liftLeft : Matrix α α R →⋆ₐ[ℂ] Matrix (α × β) (α × β) R where
  toFun X := blockDiagonal fun _ : β => X
  map_one' := blockDiagonal_one (m := α) (o := β) (α := R)
  map_mul' X Y := blockDiagonal_mul (fun _ : β => X) (fun _ : β => Y)
  map_zero' := blockDiagonal_zero (m := α) (n := α) (o := β) (α := R)
  map_add' X Y := blockDiagonal_add (fun _ : β => X) (fun _ : β => Y)
  commutes' r := by
    simp only [algebraMap_eq_diagonal]
    rw [blockDiagonal_diagonal]
    rfl
  map_star' X := by
    simp only [star_eq_conjTranspose]
    exact (blockDiagonal_conjTranspose (fun _ : β => X)).symm

theorem liftLeft_apply (X : Matrix α α R) (p q : α × β) :
    liftLeft (β := β) X p q = if p.2 = q.2 then X p.1 q.1 else 0 := by
  show blockDiagonal (fun _ : β => X) p q = _
  exact blockDiagonal_apply _ _ _

/-- The second register's matrices acting on the pair of registers, `Y ↦ 1_α ⊗ Y`: the first
register's lift with the two registers exchanged. -/
def liftRight : Matrix β β R →⋆ₐ[ℂ] Matrix (α × β) (α × β) R where
  toAlgHom := (reindexAlgEquiv ℂ R (Equiv.prodComm β α)).toAlgHom.comp
    (liftLeft (β := α)).toAlgHom
  map_star' Y := by
    show reindex _ _ (liftLeft (star Y)) = star (reindex _ _ (liftLeft Y))
    rw [map_star, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_reindex]

theorem liftRight_apply (Y : Matrix β β R) (p q : α × β) :
    liftRight (α := α) Y p q = if p.1 = q.1 then Y p.2 q.2 else 0 := by
  show liftLeft (β := α) Y (Prod.swap p) (Prod.swap q) = _
  exact liftLeft_apply _ _ _

/-- The two registers' matrices multiply entrywise. -/
theorem liftLeft_mul_liftRight (X : Matrix α α R) (Y : Matrix β β R) (p q : α × β) :
    (liftLeft (β := β) X * liftRight (α := α) Y) p q = X p.1 q.1 * Y p.2 q.2 := by
  rw [mul_apply, Finset.sum_eq_single (q.1, p.2)]
  · rw [liftLeft_apply, liftRight_apply, if_pos rfl, if_pos rfl]
  · intro r _ hr
    rw [liftLeft_apply, liftRight_apply]
    by_cases h2 : p.2 = r.2
    · have h1 : r.1 ≠ q.1 := fun h1 => hr (Prod.ext h1 h2.symm)
      rw [if_neg h1, mul_zero]
    · rw [if_neg h2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem liftRight_mul_liftLeft (X : Matrix α α R) (Y : Matrix β β R) (p q : α × β) :
    (liftRight (α := α) Y * liftLeft (β := β) X) p q = Y p.2 q.2 * X p.1 q.1 := by
  rw [mul_apply, Finset.sum_eq_single (p.1, q.2)]
  · rw [liftLeft_apply, liftRight_apply, if_pos rfl, if_pos rfl]
  · intro r _ hr
    rw [liftLeft_apply, liftRight_apply]
    by_cases h1 : p.1 = r.1
    · have h2 : r.2 ≠ q.2 := fun h2 => hr (Prod.ext h1.symm h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Lift

/-- A `⋆`-algebra homomorphism, applied entrywise to square matrices. -/
def mapMatrixStarAlgHom {A B n : Type*} [Fintype n] [DecidableEq n] [Ring A] [StarRing A]
    [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) :
    Matrix n n A →⋆ₐ[ℂ] Matrix n n B where
  toAlgHom := (f : A →ₐ[ℂ] B).mapMatrix
  map_star' X := by
    show (star X).map f = star (X.map f)
    simp only [star_eq_conjTranspose]
    exact conjTranspose_map _ fun a => map_star f a

@[simp]
theorem mapMatrixStarAlgHom_apply {A B n : Type*} [Fintype n] [DecidableEq n] [Ring A]
    [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B)
    (X : Matrix n n A) : mapMatrixStarAlgHom f X = X.map f :=
  rfl

/-- The quadratic form of the identity is the squared norm of the state. -/
theorem StateModel.qform_one_eq_norm_sq {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
    (M : StateModel 𝒞) : M.qform 1 = ‖M.ψ‖ ^ 2 := by
  rw [StateModel.qform, map_one]
  exact Op.qform_one_eq _

/-! ## The extension -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The ancilla extension** of a bipartite model by a register `α` for the first player and a
register `β` for the second, in the joint state `e`: the space `H ⊗ ℂ^{α × β}`, the state
`ψ ⊗ e`, the first player's `α × α` matrices over `𝒜` acting as `X ⊗ 1_β` and the second's
`β × β` matrices over `ℬ` acting as `1_α ⊗ Y`. -/
def expand (M : BipartiteModel 𝒞 𝒜 ℬ) (e : α × β → ℂ) :
    BipartiteModel (Matrix (α × β) (α × β) 𝒞) (Matrix α α 𝒜) (Matrix β β ℬ) where
  H := Ampl (α × β) M.H
  ψ := WithLp.toLp 2 fun p => e p • M.ψ
  π := toCLMStarAlgHom.comp (mapMatrixStarAlgHom M.π)
  πA := liftLeft.comp (mapMatrixStarAlgHom M.πA)
  πB := liftRight.comp (mapMatrixStarAlgHom M.πB)
  commute X Y := by
    show _ * _ = _ * _
    ext p q
    simp only [StarAlgHom.comp_apply, mapMatrixStarAlgHom_apply]
    rw [liftLeft_mul_liftRight, liftRight_mul_liftLeft]
    exact (M.commute _ _).eq

variable (M : BipartiteModel 𝒞 𝒜 ℬ) (e : α × β → ℂ)

theorem expand_ψ : (M.expand e).ψ = WithLp.toLp 2 (fun p => e p • M.ψ) :=
  rfl

theorem expand_π_apply (Z : Matrix (α × β) (α × β) 𝒞) :
    (M.expand e).π Z = toCLM (Z.map M.π) :=
  rfl

theorem expand_πA_smulKron (X : 𝒜) (P : Matrix α α ℂ) :
    (M.expand e).πA (smulKron X P) = liftLeft (smulKron (M.πA X) P) := by
  show liftLeft ((smulKron X P).map M.πA) = _
  congr 1
  ext a b
  simp [map_smul]

theorem expand_πB_smulKron (Y : ℬ) (Q : Matrix β β ℂ) :
    (M.expand e).πB (smulKron Y Q) = liftRight (smulKron (M.πB Y) Q) := by
  show liftRight ((smulKron Y Q).map M.πB) = _
  congr 1
  ext a b
  simp [map_smul]

/-- The action of a product operator on a product vector of the amplified space: entrywise, the
model's operator on the model's vector and the scalar Kronecker product on the ancilla's. -/
theorem toCLM_liftLeft_mul_liftRight_smulKron {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : 𝒞 →⋆ₐ[ℂ] (H →L[ℂ] H)) (a b : 𝒞)
    (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (ξ : H) :
    toCLM ((liftLeft (smulKron a P) * liftRight (smulKron b Q)).map π)
        (WithLp.toLp 2 fun p => e p • ξ : Ampl (α × β) H)
      = WithLp.toLp 2 (fun p => ((P ⊗ₖ Q) *ᵥ e) p • π (a * b) ξ) := by
  ext p
  rw [toCLM_apply, PiLp.toLp_apply, mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_apply, liftLeft_mul_liftRight, smulKron_apply, smulKron_apply, smul_mul_smul_comm,
    kronecker_apply]
  show π ((P p.1 q.1 * Q p.2 q.2) • (a * b)) (e q • ξ) = _
  rw [map_smul, map_smul, _root_.smul_apply, smul_smul, mul_comm (e q)]

omit [DecidableEq α] [DecidableEq β] in
/-- The inner product of two product vectors of the amplified space. -/
theorem inner_toLp_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : α × β → ℂ) (ξ η : H) :
    ⟪(WithLp.toLp 2 fun p => e p • ξ : Ampl (α × β) H), WithLp.toLp 2 fun p => c p • η⟫_ℂ
      = (star e ⬝ᵥ c) * ⟪ξ, η⟫_ℂ := by
  rw [PiLp.inner_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PiLp.toLp_apply, PiLp.toLp_apply, inner_smul_left, inner_smul_right, Pi.star_apply,
    RCLike.star_def]
  ring

/-- **An operator of product form acts on the extended state factor by factor**: on the model's
state as the model's operator, and on the ancilla's as the Kronecker product of the two scalar
matrices. -/
theorem expand_π_smulKron_ψ (X : 𝒜) (Y : ℬ) (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    (M.expand e).π ((M.expand e).πA (smulKron X P) * (M.expand e).πB (smulKron Y Q))
        (M.expand e).ψ
      = WithLp.toLp 2 (fun p => ((P ⊗ₖ Q) *ᵥ e) p • M.π (M.πA X * M.πB Y) M.ψ) := by
  rw [expand_πA_smulKron, expand_πB_smulKron, expand_π_apply, expand_ψ]
  exact toCLM_liftLeft_mul_liftRight_smulKron e M.π _ _ P Q M.ψ

/-- **The quadratic form of a product operator on the extended state**, before real parts. -/
theorem inner_expand_smulKron (X : 𝒜) (Y : ℬ) (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    ⟪(M.expand e).ψ, (M.expand e).π ((M.expand e).πA (smulKron X P)
        * (M.expand e).πB (smulKron Y Q)) (M.expand e).ψ⟫_ℂ
      = (star e ⬝ᵥ ((P ⊗ₖ Q) *ᵥ e)) * ⟪M.ψ, M.π (M.πA X * M.πB Y) M.ψ⟫_ℂ := by
  rw [expand_π_smulKron_ψ, expand_ψ]
  exact inner_toLp_smul e _ M.ψ _

/-- The Born probability of a product measurement on the extended state, before the ancilla's
factor is known to be real. -/
theorem bornProb_expand_smulKron_eq (X : 𝒜) (Y : ℬ) (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    (M.expand e).bornProb (smulKron X P) (smulKron Y Q)
      = ((star e ⬝ᵥ ((P ⊗ₖ Q) *ᵥ e)) * ⟪M.ψ, M.π (M.πA X * M.πB Y) M.ψ⟫_ℂ).re :=
  congrArg Complex.re (M.inner_expand_smulKron e X Y P Q)

/-- **The Born probability of a product measurement on the extended state factorizes**: the
model's Born probability times the ancilla's. Only the ancilla's two operators need to be
positive: that is what makes their quadratic form real, which is what lets the real part of the
product split. -/
theorem bornProb_expand_smulKron (X : 𝒜) (Y : ℬ) {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (M.expand e).bornProb (smulKron X P) (smulKron Y Q)
      = MIPRE.bornProb e P Q * M.bornProb X Y := by
  have hre : (star e ⬝ᵥ ((P ⊗ₖ Q) *ᵥ e)).im = 0 :=
    ((Complex.nonneg_iff.mp ((hP.kronecker hQ).dotProduct_mulVec_nonneg e)).2).symm
  rw [bornProb_expand_smulKron_eq, Complex.mul_re, hre, zero_mul, sub_zero]
  rfl

/-- The model's Born probability against the identity is its first player's squared norm. -/
theorem stateSqNorm_eq_bornProb_one (N : BipartiteModel 𝒞 𝒜 ℬ) (a : 𝒜) :
    N.stateSqNorm a = N.bornProb (star a * a) 1 := by
  rw [N.stateSqNorm_eq, bornProb, map_one, mul_one]

/-- **An inert ancilla changes nothing**: the first player's operator `X ⊗ 1` has, on the
extended state, the squared norm `‖e‖²` times the one `X` has on the model's state. -/
theorem stateSqNorm_expand_smulKron_one (X : 𝒜) :
    (M.expand e).stateSqNorm (smulKron X 1) = ‖evec e‖ ^ 2 * M.stateSqNorm X := by
  rw [stateSqNorm_eq_bornProb_one, star_smulKron_one, smulKron_mul, one_mul,
    ← smulKron_one_one (R := ℬ), bornProb_expand_smulKron M e _ _ PosSemidef.one PosSemidef.one,
    stateSqNorm_eq_bornProb_one, norm_evec_sq, MIPRE.bornProb, Matrix.one_kronecker_one,
    Matrix.one_mulVec]

/-- The same for the second player. -/
theorem swap_stateSqNorm_expand_smulKron_one (Y : ℬ) :
    (M.expand e).swap.stateSqNorm (smulKron Y 1) = ‖evec e‖ ^ 2 * M.swap.stateSqNorm Y := by
  rw [stateSqNorm_eq_bornProb_one, bornProb_swap, star_smulKron_one, smulKron_mul, one_mul,
    ← smulKron_one_one (R := 𝒜), bornProb_expand_smulKron M e _ _ PosSemidef.one PosSemidef.one,
    stateSqNorm_eq_bornProb_one, bornProb_swap, norm_evec_sq, MIPRE.bornProb,
    Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- **The norm of the extended state is the product of the norms.** -/
theorem norm_expand_state : ‖(M.expand e).ψ‖ = ‖evec e‖ * ‖M.ψ‖ := by
  have h3 := M.bornProb_expand_smulKron e 1 1 PosSemidef.one PosSemidef.one
  rw [smulKron_one_one, smulKron_one_one] at h3
  have h : ‖(M.expand e).ψ‖ ^ 2 = (‖evec e‖ * ‖M.ψ‖) ^ 2 := by
    rw [← (M.expand e).qform_one_eq_norm_sq, mul_pow, ← M.qform_one_eq_norm_sq,
      show (M.expand e).qform 1 = (M.expand e).bornProb 1 1 by
        rw [BipartiteModel.bornProb, map_one, map_one, mul_one], h3,
      show M.bornProb 1 1 = M.qform 1 by rw [BipartiteModel.bornProb, map_one, map_one, mul_one],
      norm_evec_sq, MIPRE.bornProb, Matrix.one_kronecker_one, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

end BipartiteModel

end MIPRE

end
end

/- MIPRE.Foundations.Swap -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Exchanging the two players

A game whose question distribution and decision predicate are both symmetric in the players is
unchanged by exchanging them, and so is the value of a strategy once the state is swapped
(`povmValue_swapVec_of_symm`). That is what turns a one-sided soundness statement --- one proved
about Alice's measurements, with Bob's only as the other party --- into the statement about
**Bob's**, with no second proof: apply it to `(MB, MA)` on `swapVec ψ`, and read the conclusion
back through `norm_stateVecB`. In a bipartite model the exchange is `BipartiteModel.swap`, and the
statement is proved once there (`BipartiteModel.povmValue_eq_of_bornProb_swap`).

The Pauli basis test is such a game: every rule of its decider is written in both orientations
(`MIPRE.QLD.accepts_symm`) and its sampler draws an *ordered* edge of a symmetric type graph
(`MIPRE.QLD.qldGame_mu_symm`). Its combining stage needs both players' commutation bounds, which
is why this is here.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## In a bipartite model

In a model the exchange of the players is `BipartiteModel.swap`, and the two players' operators
commute, so a Born probability is symmetric with no reindexing at all (`bornProb_swap`). The
value statement is proved once, for any two models whose Born probabilities agree with the
players exchanged (`povmValue_eq_of_bornProb_swap`): the swapped model is one
(`povmValue_swap_of_symm`), and the tensor-product model of the swapped vector is another,
which is the matrix statement below. -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

variable [PartialOrder 𝒜] [PartialOrder ℬ] {X A : Type*} [Fintype X] [Fintype A]

/-- **The value of a strategy for a symmetric game is unchanged by exchanging the players**, in
any model whose Born probabilities are those of `M` with the players exchanged. Both halves of
the hypothesis on the game are needed: the question distribution is symmetric, and the decider
accepts a swapped question pair with the answers swapped too. -/
theorem povmValue_eq_of_bornProb_swap {𝒞' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞']
    (M' : BipartiteModel 𝒞' ℬ 𝒜) (hM : ∀ a b, M'.bornProb b a = M.bornProb a b)
    {G : Game X X A A} (MA : X → POVMIn A 𝒜) (MB : X → POVMIn A ℬ)
    (hμ : ∀ x y, G.μ x y = G.μ y x) (hD : ∀ x y a b, G.D x y a b = G.D y x b a) :
    M'.povmValue G MB MA = M.povmValue G MA MB := by
  have hterm : ∀ x y : X, G.μ x y * M'.condWin G MB MA x y
      = G.μ y x * M.condWin G MA MB y x := by
    intro x y
    have hcw : M'.condWin G MB MA x y = M.condWin G MA MB y x := by
      have h : ∀ a b : A,
          (if G.D x y a b then (1 : ℝ) else 0) * M'.bornProb ((MB x).op a) ((MA y).op b)
            = (if G.D y x b a then (1 : ℝ) else 0) * M.bornProb ((MA y).op b) ((MB x).op a) := by
        intro a b
        rw [hM, hD x y a b]
      rw [condWin, condWin, Finset.sum_congr rfl fun a (_ : a ∈ univ) =>
        Finset.sum_congr rfl fun b (_ : b ∈ univ) => h a b]
      exact Finset.sum_comm
    rw [hμ x y, hcw]
  rw [povmValue, povmValue, Finset.sum_congr rfl fun x (_ : x ∈ univ) =>
    Finset.sum_congr rfl fun y (_ : y ∈ univ) => hterm x y]
  exact Finset.sum_comm

/-- **Exchanging the players in the model**: the value of a strategy for a symmetric game is the
value of the exchanged strategy in the swapped model. -/
theorem povmValue_swap_of_symm {G : Game X X A A} (MA : X → POVMIn A 𝒜) (MB : X → POVMIn A ℬ)
    (hμ : ∀ x y, G.μ x y = G.μ y x) (hD : ∀ x y a b, G.D x y a b = G.D y x b a) :
    M.swap.povmValue G MB MA = M.povmValue G MA MB :=
  M.povmValue_eq_of_bornProb_swap M.swap M.bornProb_swap MA MB hμ hD

end BipartiteModel

variable {X A dA dB : Type*} [Fintype X] [Fintype A] [Fintype dA] [DecidableEq dA]
  [Fintype dB] [DecidableEq dB]

omit [DecidableEq dA] [DecidableEq dB] in
/-- **Swapping the state exchanges the two factors of a Born probability.** -/
theorem bornProb_swapVec (ψ : dA × dB → ℂ) (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) :
    bornProb (swapVec ψ) EB EA = bornProb ψ EA EB := by
  classical
  have inner : ∀ (i : dA) (j : dB),
      (((EB ⊗ₖ EA) *ᵥ swapVec ψ) (j, i)) = (((EA ⊗ₖ EB) *ᵥ ψ) (i, j)) := by
    intro i j
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Fintype.sum_equiv (Equiv.prodComm dB dA) _ _ fun q => ?_
    obtain ⟨l, k⟩ := q
    show (EB ⊗ₖ EA) (j, i) (l, k) * (swapVec ψ) (l, k)
        = (EA ⊗ₖ EB) (i, j) (k, l) * ψ (k, l)
    show EB j l * EA i k * ψ (k, l) = EA i k * EB j l * ψ (k, l)
    ring
  have key : star (swapVec ψ) ⬝ᵥ ((EB ⊗ₖ EA) *ᵥ swapVec ψ)
      = star ψ ⬝ᵥ ((EA ⊗ₖ EB) *ᵥ ψ) := by
    rw [dotProduct, dotProduct]
    refine Fintype.sum_equiv (Equiv.prodComm dB dA) _ _ fun p => ?_
    obtain ⟨j, i⟩ := p
    show star (swapVec ψ) (j, i) * (((EB ⊗ₖ EA) *ᵥ swapVec ψ) (j, i))
        = star ψ (i, j) * (((EA ⊗ₖ EB) *ᵥ ψ) (i, j))
    rw [inner i j]
    rfl
  rw [bornProb, bornProb, key]

omit [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] in
@[simp] theorem swapVec_swapVec (ψ : dA × dB → ℂ) : swapVec (swapVec ψ) = ψ := rfl

/-- **The value of a strategy for a symmetric game is unchanged by exchanging the players.** Both
halves of the hypothesis are needed, and both are properties of the *game*: the question
distribution is symmetric, and the decider accepts a swapped question pair with the answers
swapped too. -/
theorem povmValue_swapVec_of_symm {G : Game X X A A} (ψ : dA × dB → ℂ)
    (MA : X → POVM A dA) (MB : X → POVM A dB)
    (hμ : ∀ x y, G.μ x y = G.μ y x) (hD : ∀ x y a b, G.D x y a b = G.D y x b a) :
    povmValue G (swapVec ψ) MB MA = povmValue G ψ MA MB := by
  rw [povmValue_eq_tensor, povmValue_eq_tensor]
  exact (BipartiteModel.tensor ψ).povmValue_eq_of_bornProb_swap
    (BipartiteModel.tensor (swapVec ψ))
    (fun X Y => by rw [← bornProb_eq_tensor, ← bornProb_eq_tensor, bornProb_swapVec]) _ _ hμ hD

end MIPRE

end

end

/- MIPRE.Foundations.Linearity -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Approximate linearity gives exact linearity

Blueprint `thm:linearity`, the quantum linearity test. A family of observables
`{O^u}_{u in F_q^n}` that is *approximately* linear --- `O^u O^{u'}` close to `O^{u + u'}` on
average, in the state-dependent distance --- is close on average to a family that is *exactly*
linear, after adjoining an ancilla register to one player.

The paper imports this from Natarajan--Vidick; it is proved here. The route is the one the
blueprint's proof text names, and every step of it is already in this repository:

* **Parseval.** The Fourier transform `A_e = |V|^{-1} sum_a (-1)^{<a,e>} O^a` of the family
  against the characters of the trace form has `sum_e A_e^2 = |V|^{-1} sum_a (O^a)^2 = Id`
  whenever each `O^a` is an involution. So `{A_e^2}` is a POVM --- **exactly**, with no
  appeal to the approximate linearity, which is the one surprise of the argument.
* **Naimark.** `exists_projective_dilation` dilates that POVM to a projective measurement
  `{P_e}` on `d x V`, compressed back by the isometry that pads with the ancilla state `|0>`.
* **Inversion.** `L^u = sum_e (-1)^{<u,e>} P_e` is then exactly linear --- `L^u L^{u'} =
  L^{u+u'}` and `L^0 = Id` --- because the `P_e` are mutually orthogonal projections, and its
  compression is `sum_e (-1)^{<u,e>} A_e^2`, which the same character sum identifies with
  `|V|^{-1} sum_a O^a O^{a+u}`.
* **The estimate.** That average is where the hypothesis enters, and it enters once:
  `|V|^{-2} sum_{a,b} <psi| O^a O^b O^{a+b} |psi>` is the hypothesis written out, so the
  closeness of `L^u` to `O^u` on the extended state carries the *same* `delta`, with no square
  root and no loss in the exponent.

The one thing to watch is which distance the hypothesis is in. It is the state-dependent one of
`def:state-distance` --- not the Hilbert--Schmidt distance of `thm:gowers-hatami` --- so this is
not Gowers--Hatami with a different normalization; the exact-POVM step above replaces the
approximate-representation machinery entirely.
-/

noncomputable section

namespace MIPRE

open Finset Matrix MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## The Fourier transform of a family of operators -/

/-- **The Fourier transform** of a family of operators indexed by `V = F_q^n`, against the
characters of the trace form. This is `MIPRE.Weyl.proj` with the index group decoupled from the
space the operators act on, and with no group law assumed. -/
def fourierOf (O : (n → F) → Matrix d d ℂ) (e : n → F) : Matrix d d ℂ :=
  (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, sgn (trDot a e) • O a

theorem fourierOf_conjTranspose {O : (n → F) → Matrix d d ℂ} (hsa : ∀ a, (O a)ᴴ = O a)
    (e : n → F) : (fourierOf O e)ᴴ = fourierOf O e := by
  rw [fourierOf, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Finset.sum_congr rfl fun a (_ : a ∈ univ) => by
      rw [Matrix.conjTranspose_smul, star_sgn, hsa a]]
  congr 1
  simp

theorem fourierOf_posSemidef {O : (n → F) → Matrix d d ℂ} (hsa : ∀ a, (O a)ᴴ = O a)
    (e : n → F) : (fourierOf O e * fourierOf O e).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (fourierOf O e)
  rwa [fourierOf_conjTranspose hsa e] at h

/-- **The character sum that carries the whole argument.** Summing the squares of the Fourier
coefficients against a character collapses the double sum to a single one: only the pairs with
`b = a + u` survive. -/
theorem sum_sgn_smul_fourierOf_sq (O : (n → F) → Matrix d d ℂ) (u : n → F) :
    ∑ e : n → F, sgn (trDot u e) • (fourierOf O e * fourierOf O e)
      = (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, O a * O (a + u) := by
  classical
  have hN : (Fintype.card (n → F) : ℂ) ≠ 0 := card_ne_zero
  -- one term, with the three characters merged
  have hterm : ∀ e : n → F, sgn (trDot u e) • (fourierOf O e * fourierOf O e)
      = ((Fintype.card (n → F) : ℂ)⁻¹ * (Fintype.card (n → F) : ℂ)⁻¹) •
          ∑ a : n → F, ∑ b : n → F, sgn (trDot (u + a + b) e) • (O a * O b) := by
    intro e
    have hexp : fourierOf O e * fourierOf O e
        = ((Fintype.card (n → F) : ℂ)⁻¹ * (Fintype.card (n → F) : ℂ)⁻¹) •
            ∑ a : n → F, ∑ b : n → F, (sgn (trDot a e) * sgn (trDot b e)) • (O a * O b) := by
      rw [fourierOf, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_smul, smul_smul]
    rw [hexp, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, trDot_add_left, trDot_add_left, sgn_add, sgn_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => hterm e, ← Finset.smul_sum]
  -- exchange the sums, so that the character sum can be evaluated
  rw [show (∑ e : n → F, ∑ a : n → F, ∑ b : n → F, sgn (trDot (u + a + b) e) • (O a * O b))
      = ∑ a : n → F, ∑ b : n → F, (∑ e : n → F, sgn (trDot (u + a + b) e)) • (O a * O b) from by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_smul]]
  -- only `b = a + u` contributes
  have hinner : ∀ a : n → F,
      (∑ b : n → F, (∑ e : n → F, sgn (trDot (u + a + b) e)) • (O a * O b))
        = (Fintype.card (n → F) : ℂ) • (O a * O (a + u)) := by
    intro a
    refine (Finset.sum_eq_single_of_mem (a + u) (mem_univ _) fun b _ hb => ?_).trans ?_
    · have hne : u + a + b ≠ 0 := fun h => hb (by
        rw [← (add_eq_zero_iff_vec (u + a) b).mp h]
        exact add_comm u a)
      rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [trDot_comm],
        sum_sgn_trDot hne, zero_smul]
    · congr 1
      rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
          rw [show u + a + (a + u) = 0 from by rw [add_comm a u, add_self_vec],
            trDot_zero_left],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sgn_zero, mul_one]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => hinner a, ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp

/-- **Parseval.** The squares of the Fourier coefficients of a family of *involutions* form a
POVM --- exactly, with no appeal to any approximate linearity. -/
theorem sum_fourierOf_sq (O : (n → F) → Matrix d d ℂ) (hinv : ∀ a, O a * O a = 1) :
    ∑ e : n → F, (fourierOf O e * fourierOf O e) = 1 := by
  classical
  have h := sum_sgn_smul_fourierOf_sq O 0
  simp only [trDot_zero_left, sgn_zero, one_smul, add_zero] at h
  rw [h, Finset.sum_congr rfl fun a (_ : a ∈ univ) => hinv a, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ card_ne_zero, one_smul]

/-- **The two-field transform of a product family factorizes.** The combined measurement of a
pair of parameters is the product of the two one-parameter measurements --- with no hypothesis, the
double average simply splitting. -/
theorem fourierOf_pair_mul (A B : F → Matrix d d ℂ) (a b : F) :
    fourierOf (fun v : Fin 2 → F => A (v 0) * B (v 1)) (pairVec a b)
      = trFourier A a * trFourier B b := by
  classical
  have hcard : (Fintype.card (Fin 2 → F) : ℂ) = (Fintype.card F : ℂ) * (Fintype.card F : ℂ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [fourierOf, sum_pairVec, hcard, trFourier, trFourier, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Finset.sum_mul]
  rw [mul_inv]
  refine congrArg _ ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, smul_smul, trDot_pairVec, sgn_add, pairVec_zero, pairVec_one]

/-- **Parseval for a family of operators against a state.** The transform is an isometry up to
the normalization, so an average bound on the family is a summed bound on the transform and
conversely. This is the dictionary between an `F_q`-valued measurement and its binary
observables. -/
theorem sum_stateSqNorm_fourierOf {dB : Type*} [Fintype dB] [DecidableEq dB]
    (ψ : d × dB → ℂ) (M : (n → F) → Matrix d d ℂ) :
    ∑ e : n → F, stateSqNorm ψ (fourierOf M e)
      = (Fintype.card (n → F) : ℝ)⁻¹ * ∑ a : n → F, stateSqNorm ψ (M a) := by
  classical
  have hvec : ∀ e : n → F, (aOp (fourierOf M e) : Matrix (d × dB) _ ℂ) *ᵥ ψ
      = fourierVec (fun a => (aOp (M a) : Matrix (d × dB) _ ℂ) *ᵥ ψ) e := by
    intro e
    rw [fourierOf, aOp_smul, aOp_sum, Matrix.smul_mulVec, fourierVec]
    congr 1
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun a _ => by rw [aOp_smul, Matrix.smul_mulVec]
  have hnorm : ∀ (v : Matrix d d ℂ), stateSqNorm ψ v
      = ‖evec ((aOp v : Matrix (d × dB) _ ℂ) *ᵥ ψ)‖ ^ 2 := fun v => rfl
  rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by rw [hnorm, hvec e],
    Finset.sum_congr rfl fun a (_ : a ∈ univ) => hnorm (M a)]
  exact sum_norm_fourierVec_sq (fun a => (aOp (M a) : Matrix (d × dB) _ ℂ) *ᵥ ψ)

/-! ## The exactly linear family -/

/-- **The exactly linear family, on the extended space.** The Fourier transform of the family is
dilated to a projective measurement on `d x V` (`exists_projective_dilation`), and inverting the
transform on the dilation gives a family that is *exactly* linear: `L^u L^{u'} = L^{u + u'}`, with
the identity at `0`. Its compression to the `|0>`-slice is the average
`|V|^{-1} sum_a O^a O^{a+u}`, which is what the closeness estimate compares with `O^u`.

The whole family is dilated by **one** isometry, question-independent, which is what lets the
estimate be taken against a single state. -/
theorem exists_exactly_linear {X : Type*} [Fintype X] (O : X → (n → F) → Matrix d d ℂ)
    (hsa : ∀ x a, (O x a)ᴴ = O x a) (hinv : ∀ x a, O x a * O x a = 1) :
    ∃ L : X → (n → F) → Matrix (d × (n → F)) (d × (n → F)) ℂ,
      (∀ x u, (L x u)ᴴ = L x u) ∧
      (∀ x u u', L x u * L x u' = L x (u + u')) ∧
      (∀ x, L x 0 = 1) ∧
      (∀ x u, (ancillaEmbed d (0 : n → F))ᴴ * (L x u * ancillaEmbed d (0 : n → F))
        = (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, O x a * O x (a + u)) := by
  classical
  obtain ⟨P, hPsa, hPidem, hPsum, hPcomp⟩ :=
    exists_projective_dilation (d := d) (A := n → F) (X := X) (0 : n → F)
      (E := fun x e => fourierOf (O x) e * fourierOf (O x) e)
      (fun x e => fourierOf_posSemidef (hsa x) e)
      (fun x => sum_fourierOf_sq (O x) (hinv x))
  have hPVM : ∀ x, IsPVM (P x) := fun x =>
    { isSelfAdjoint := fun e => by rw [← Matrix.star_eq_conjTranspose, hPsa x e]
      idem := hPidem x
      sum_eq_one := hPsum x }
  refine ⟨fun x u => ∑ e : n → F, sgn (trDot u e) • P x e, ?_, ?_, ?_, ?_⟩
  · intro x u
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun e _ => by
      rw [Matrix.conjTranspose_smul, star_sgn, (hPVM x).isSelfAdjoint e]
  · intro x u u'
    have hstep : ∀ e : n → F,
        (sgn (trDot u e) • P x e) * ∑ e' : n → F, sgn (trDot u' e') • P x e'
          = sgn (trDot (u + u') e) • P x e := by
      intro e
      rw [Matrix.mul_sum]
      refine (Finset.sum_eq_single_of_mem e (mem_univ e) fun e' _ he' => ?_).trans ?_
      · rw [Matrix.smul_mul, Matrix.mul_smul, (hPVM x).orthogonal (Ne.symm he'), smul_zero,
          smul_zero]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hPVM x).idem e, trDot_add_left, sgn_add]
    rw [Finset.sum_mul, Finset.sum_congr rfl fun e (_ : e ∈ univ) => hstep e]
  · intro x
    show ∑ e : n → F, sgn (trDot (0 : n → F) e) • P x e = 1
    rw [Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
      rw [trDot_zero_left, sgn_zero, one_smul]]
    exact hPsum x
  · intro x u
    show (ancillaEmbed d (0 : n → F))ᴴ * ((∑ e : n → F, sgn (trDot u e) • P x e)
        * ancillaEmbed d (0 : n → F)) = _
    rw [Matrix.sum_mul, Matrix.mul_sum,
      Finset.sum_congr rfl fun e (_ : e ∈ univ) => by
        rw [Matrix.smul_mul, Matrix.mul_smul, hPcomp x e],
      sum_sgn_smul_fourierOf_sq]

/-! ## Adjoining an ancilla to one party -/

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **The one-sided extension of a state**: an ancilla register in the fixed state `|a₀⟩`,
adjoined to the **first** party only. `expVec` splits an ancilla *pair* between the two parties;
this is the asymmetric extension `thm:linearity` needs, the exactly linear observables living on
the first party's enlarged space and the second party untouched. -/
def extVecA {A : Type*} [Fintype A] [DecidableEq A] (ψ : dA × dB → ℂ) (a₀ : A) :
    (dA × A) × dB → ℂ :=
  ((ancillaEmbed dA a₀) ⊗ₖ (1 : Matrix dB dB ℂ)) *ᵥ ψ

section Ext

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem ancillaEmbed_kron_isometry (a₀ : A) :
    (((ancillaEmbed dA a₀) ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ *
        ((ancillaEmbed dA a₀) ⊗ₖ (1 : Matrix dB dB ℂ)))
      = (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ancillaEmbed_isometry, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The extension does not change the norm: the padding is an isometry. -/
theorem norm_evec_extVecA (ψ : dA × dB → ℂ) (a₀ : A) :
    ‖evec (extVecA ψ a₀)‖ = ‖evec ψ‖ :=
  norm_evec_mulVec_eq (ancillaEmbed_kron_isometry a₀) ψ

/-- **An operator with an inert ancilla commutes with the padding isometry.** -/
theorem kron_one_mul_ancillaEmbed (a₀ : A) (M : Matrix dA dA ℂ) :
    (M ⊗ₖ (1 : Matrix A A ℂ)) * ancillaEmbed dA a₀ = ancillaEmbed dA a₀ * M := by
  ext p j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (j, a₀) (mem_univ _) fun q _ hq => by
      simp [ancillaEmbed, hq],
    Finset.sum_eq_single_of_mem p.1 (mem_univ _) fun k _ hk => by
      have hz : ancillaEmbed dA a₀ p k = 0 :=
        show (if p = (k, a₀) then (1 : ℂ) else 0) = 0 from
          if_neg fun h => hk (congrArg Prod.fst h).symm
      rw [hz, zero_mul]]
  by_cases h : p.2 = a₀
  · simp [ancillaEmbed, Matrix.one_apply, h, Prod.ext_iff]
  · simp [ancillaEmbed, h, Prod.ext_iff]

/-- The same, on the other side of the isometry. -/
theorem ancillaEmbed_conjTranspose_mul_kron_one (a₀ : A) (M : Matrix dA dA ℂ) :
    (ancillaEmbed dA a₀)ᴴ * (M ⊗ₖ (1 : Matrix A A ℂ)) = M * (ancillaEmbed dA a₀)ᴴ := by
  have h := congrArg Matrix.conjTranspose (kron_one_mul_ancillaEmbed a₀ (Mᴴ))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at h
  exact h

/-- **Compressing a product whose right factor has an inert ancilla.** -/
theorem compress_mul_kron_one (a₀ : A) (M : Matrix dA dA ℂ) (Y : Matrix (dA × A) (dA × A) ℂ) :
    (ancillaEmbed dA a₀)ᴴ * (Y * (M ⊗ₖ (1 : Matrix A A ℂ)) * ancillaEmbed dA a₀)
      = (ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀) * M := by
  calc (ancillaEmbed dA a₀)ᴴ * (Y * (M ⊗ₖ (1 : Matrix A A ℂ)) * ancillaEmbed dA a₀)
      = (ancillaEmbed dA a₀)ᴴ * (Y * ((M ⊗ₖ (1 : Matrix A A ℂ)) * ancillaEmbed dA a₀)) := by
        rw [Matrix.mul_assoc Y]
    _ = (ancillaEmbed dA a₀)ᴴ * (Y * (ancillaEmbed dA a₀ * M)) := by
        rw [kron_one_mul_ancillaEmbed]
    _ = (ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀ * M) := by
        rw [Matrix.mul_assoc Y]
    _ = (ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀) * M := by
        rw [Matrix.mul_assoc ((ancillaEmbed dA a₀)ᴴ) (Y * ancillaEmbed dA a₀) M]

/-- **Compressing a product whose left factor has an inert ancilla.** -/
theorem compress_kron_one_mul (a₀ : A) (M : Matrix dA dA ℂ) (Y : Matrix (dA × A) (dA × A) ℂ) :
    (ancillaEmbed dA a₀)ᴴ * ((M ⊗ₖ (1 : Matrix A A ℂ)) * Y * ancillaEmbed dA a₀)
      = M * ((ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀)) := by
  calc (ancillaEmbed dA a₀)ᴴ * ((M ⊗ₖ (1 : Matrix A A ℂ)) * Y * ancillaEmbed dA a₀)
      = (ancillaEmbed dA a₀)ᴴ * ((M ⊗ₖ (1 : Matrix A A ℂ)) * (Y * ancillaEmbed dA a₀)) := by
        rw [Matrix.mul_assoc (M ⊗ₖ (1 : Matrix A A ℂ))]
    _ = (ancillaEmbed dA a₀)ᴴ * (M ⊗ₖ (1 : Matrix A A ℂ)) * (Y * ancillaEmbed dA a₀) := by
        rw [Matrix.mul_assoc ((ancillaEmbed dA a₀)ᴴ) (M ⊗ₖ (1 : Matrix A A ℂ))
          (Y * ancillaEmbed dA a₀)]
    _ = M * (ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀) := by
        rw [ancillaEmbed_conjTranspose_mul_kron_one]
    _ = M * ((ancillaEmbed dA a₀)ᴴ * (Y * ancillaEmbed dA a₀)) := by
        rw [Matrix.mul_assoc M ((ancillaEmbed dA a₀)ᴴ) (Y * ancillaEmbed dA a₀)]

/-- The conjugation identity: a quadratic form on the extended state is the quadratic form of the
**compressed** operator on the original one. -/
theorem qform_extVecA (ψ : dA × dB → ℂ) (a₀ : A) (M : Matrix (dA × A) (dA × A) ℂ) :
    qform (extVecA ψ a₀) (aOp M : Matrix ((dA × A) × dB) _ ℂ)
      = qform ψ (aOp ((ancillaEmbed dA a₀)ᴴ * (M * ancillaEmbed dA a₀))) := by
  rw [qform, qform, extVecA, dotProduct_mulVec_conj]
  congr 2
  rw [aOp, aOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end Ext

/-! ## The distance between two unitaries, as a quadratic form -/

/-- **Expanding a squared distance.** For `A` and `B` with `AᴴA = BᴴB = 1` --- observables, or
products of them --- the state-dependent squared distance is `2` minus the two orders of the
overlap. Keeping both orders rather than combining them into a real part is what lets the
linearity estimate be matched term by term against its hypothesis. -/
theorem stateSqNorm_sub_of_isometry {ψ : dA × dB → ℂ} (hψ : ‖evec ψ‖ = 1)
    {A B : Matrix dA dA ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    stateSqNorm ψ (A - B)
      = 2 - qform ψ (aOp (Aᴴ * B)) - qform ψ (aOp (Bᴴ * A)) := by
  have hexp : (A - B)ᴴ * (A - B) = (1 - Aᴴ * B) + (1 - Bᴴ * A) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hB]
    abel
  rw [stateSqNorm, stateNorm]
  show snorm ψ (aOp (A - B) : Matrix (dA × dB) _ ℂ) ^ 2 = _
  have hone : qform ψ (aOp (1 : Matrix dA dA ℂ) : Matrix (dA × dB) _ ℂ) = 1 := by
    rw [aOp_one]
    exact qform_one _ hψ
  rw [snorm_sq_eq_qform, aOp_conjTranspose, ← aOp_mul, hexp, aOp_add, qform_add, aOp_sub,
    aOp_sub, qform_sub, qform_sub, hone]
  ring

/-! ## The theorem -/

section Main

variable {X : Type*} [Fintype X]

omit [DecidableEq F] in
/-- A product of two involutions is unitary, which is all the expansion of the hypothesis's
squared distance needs. -/
theorem conjTranspose_mul_self_of_involution {O : X → (n → F) → Matrix dA dA ℂ}
    (hsa : ∀ x a, (O x a)ᴴ = O x a) (hinv : ∀ x a, O x a * O x a = 1) (x : X) (a b : n → F) :
    (O x a * O x b)ᴴ * (O x a * O x b) = 1 := by
  rw [Matrix.conjTranspose_mul, hsa, hsa, Matrix.mul_assoc, ← Matrix.mul_assoc (O x a),
    hinv, Matrix.one_mul, hinv]

/-- **`thm:linearity`.** A family of observables that is approximately linear on average is, after
adjoining an ancilla register to the first party, *exactly* linear --- a representation of `F_q^n`
by commuting involutions, with the identity at `0` --- and close to the original family, with the
**same** average error: the linearity defect is transported, not merely bounded. -/
theorem exists_exactly_linear_close {ψ : dA × dB → ℂ} (hψ : ‖evec ψ‖ = 1)
    (O : X → (n → F) → Matrix dA dA ℂ)
    (hsa : ∀ x a, (O x a)ᴴ = O x a) (hinv : ∀ x a, O x a * O x a = 1) :
    ∃ L : X → (n → F) → Matrix (dA × (n → F)) (dA × (n → F)) ℂ,
      (∀ x u, (L x u)ᴴ = L x u) ∧
      (∀ x u u', L x u * L x u' = L x (u + u')) ∧
      (∀ x, L x 0 = 1) ∧
      (∀ x, ∑ u : n → F, (Fintype.card (n → F) : ℝ)⁻¹ *
              stateSqNorm (extVecA ψ (0 : n → F)) (L x u - aOp (O x u))
            = ∑ a : n → F, ∑ b : n → F,
                ((Fintype.card (n → F) : ℝ)⁻¹ * (Fintype.card (n → F) : ℝ)⁻¹) *
                  stateSqNorm ψ (O x a * O x b - O x (a + b))) := by
  classical
  obtain ⟨L, hLsa, hLmul, hL0, hLcomp⟩ := exists_exactly_linear O hsa hinv
  refine ⟨L, hLsa, hLmul, hL0, fun x => ?_⟩
  set N : ℕ := Fintype.card (n → F) with hNdef
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNC : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hinvo : ∀ a b : n → F, a + b + b = a := fun a b => by
    rw [add_assoc, add_self_vec, add_zero]
  -- **the left-hand side, one term.** The compression of the exactly linear observable is the
  -- average `|V|^{-1} sum_a O^a O^{a+u}`, and the distance expands into the two orders of the
  -- overlap of that average with `O^u`.
  have hleft : ∀ u : n → F, stateSqNorm (extVecA ψ (0 : n → F)) (L x u - aOp (O x u))
      = 2 - (N : ℝ)⁻¹ * (∑ a : n → F, qform ψ (aOp (O x a * O x (a + u) * O x u)))
        - (N : ℝ)⁻¹ * ∑ a : n → F, qform ψ (aOp (O x u * O x a * O x (a + u))) := by
    intro u
    have hLu : (L x u)ᴴ * L x u = 1 := by rw [hLsa x u, hLmul, add_self_vec, hL0]
    have hOu : (aOp (O x u) : Matrix (dA × (n → F)) _ ℂ)ᴴ * aOp (O x u) = 1 := by
      rw [aOp_conjTranspose, ← aOp_mul, hsa x u, hinv x u, aOp_one]
    have hc1 : (ancillaEmbed dA (0 : n → F))ᴴ *
          (L x u * aOp (O x u) * ancillaEmbed dA (0 : n → F))
        = ((N : ℂ)⁻¹ • ∑ a : n → F, O x a * O x (a + u)) * O x u := by
      rw [aOp, compress_mul_kron_one, hLcomp x u]
    have hc2 : (ancillaEmbed dA (0 : n → F))ᴴ *
          (aOp (O x u) * L x u * ancillaEmbed dA (0 : n → F))
        = O x u * ((N : ℂ)⁻¹ • ∑ a : n → F, O x a * O x (a + u)) := by
      rw [aOp, compress_kron_one_mul, hLcomp x u]
    have hq1 : qform (extVecA ψ (0 : n → F))
          (aOp (L x u * aOp (O x u)) : Matrix ((dA × (n → F)) × dB) _ ℂ)
        = (N : ℝ)⁻¹ * ∑ a : n → F, qform ψ (aOp (O x a * O x (a + u) * O x u)) := by
      rw [qform_extVecA, hc1, Matrix.smul_mul, Finset.sum_mul, hNC, aOp_smul, qform_smul_real,
        aOp_sum, qform_sum]
    have hq2 : qform (extVecA ψ (0 : n → F))
          (aOp (aOp (O x u) * L x u) : Matrix ((dA × (n → F)) × dB) _ ℂ)
        = (N : ℝ)⁻¹ * ∑ a : n → F, qform ψ (aOp (O x u * O x a * O x (a + u))) := by
      rw [qform_extVecA, hc2, Matrix.mul_smul, Finset.mul_sum, hNC, aOp_smul, qform_smul_real,
        aOp_sum, qform_sum]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [← Matrix.mul_assoc])
    rw [stateSqNorm_sub_of_isometry (by rw [norm_evec_extVecA]; exact hψ) hLu hOu, hLsa x u,
      aOp_conjTranspose, hsa x u, hq1, hq2]
  -- **the right-hand side, one term.**
  have hright : ∀ u a : n → F, stateSqNorm ψ (O x a * O x (a + u) - O x u)
      = 2 - qform ψ (aOp (O x (a + u) * O x a * O x u))
        - qform ψ (aOp (O x u * O x a * O x (a + u))) := by
    intro u a
    rw [stateSqNorm_sub_of_isometry hψ (conjTranspose_mul_self_of_involution hsa hinv x a (a + u))
        (by rw [hsa x u, hinv x u]),
      Matrix.conjTranspose_mul, hsa, hsa, hsa x u]
    congr 2
    rw [← Matrix.mul_assoc]
  -- splitting a constant off an average
  have hsplit : ∀ f g : (n → F) → ℝ,
      ∑ a : n → F, (N : ℝ)⁻¹ * (2 - f a - g a)
        = 2 - (N : ℝ)⁻¹ * (∑ a : n → F, f a) - (N : ℝ)⁻¹ * ∑ a : n → F, g a := by
    intro f g
    rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) =>
        show (N : ℝ)⁻¹ * (2 - f a - g a)
          = (N : ℝ)⁻¹ * 2 - (N : ℝ)⁻¹ * f a - (N : ℝ)⁻¹ * g a from by ring,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← hNdef, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    field_simp
  -- **the two sides agree one `u` at a time**, after reindexing the average by `a ↦ a + u`.
  have hkey : ∀ u : n → F, stateSqNorm (extVecA ψ (0 : n → F)) (L x u - aOp (O x u))
      = ∑ a : n → F, (N : ℝ)⁻¹ * stateSqNorm ψ (O x a * O x (a + u) - O x u) := by
    intro u
    have hre : ∑ a : n → F, qform ψ (aOp (O x (a + u) * O x a * O x u))
        = ∑ a : n → F, qform ψ (aOp (O x a * O x (a + u) * O x u)) :=
      Fintype.sum_equiv (Equiv.addRight u) _ _ fun a => by
        rw [Equiv.coe_addRight, hinvo a u]
    have hRHS : ∑ a : n → F, (N : ℝ)⁻¹ * stateSqNorm ψ (O x a * O x (a + u) - O x u)
        = 2 - (N : ℝ)⁻¹ * (∑ a : n → F, qform ψ (aOp (O x (a + u) * O x a * O x u)))
          - (N : ℝ)⁻¹ * ∑ a : n → F, qform ψ (aOp (O x u * O x a * O x (a + u))) := by
      rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => by rw [hright u a]]
      exact hsplit _ _
    rw [hleft u, hRHS, hre]
  -- and then one reindexing of the double average
  rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [hkey u]]
  rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => Finset.mul_sum univ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun u => ?_
  rw [Equiv.coe_addLeft]
  show (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * stateSqNorm ψ (O x a * O x (a + u) - O x u))
    = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * stateSqNorm ψ (O x a * O x (a + u) - O x (a + (a + u)))
  rw [show a + (a + u) = u from by rw [← add_assoc, add_self_vec, zero_add], mul_assoc]

end Main

end MIPRE

end

end


