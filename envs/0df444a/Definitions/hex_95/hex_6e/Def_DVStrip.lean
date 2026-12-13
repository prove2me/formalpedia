-- Prove2me | Definitions.hex_95.hex_6e.Def_DVStrip
-- name    : DVStrip
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:33:46.886435+00:00
-- url     : https://prove2.me/theorems/956e1cb4-3cf7-5c7e-b54f-89e7e14aaa6a
-- title:
--   Finite averaging operators and interpolation on a strip
-- statement:
--   A weighted average in one coordinate acts on functions on a finite product. The strip construction associates an analytic family to a list of projections and bounds the trace pairing on the boundary lines. A common order for the output tests can then be chosen by integer arithmetic.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.SpectralJensen, Delayed.Proof.Twist, Delayed.Proof.SiteAverage, Delayed.Proof.SiteContraction.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

section

/- Delayed.Proof.SpectralJensen -/
/-!
# Power sums on the support of a probability distribution

Jensen's inequality on the nonzero weights bounds the power sum by that
of the uniform distribution on the support. The inequality reverses at
order one. For a density matrix, the support size is its rank.
-/

namespace Delayed.Proof

variable {ι : Type*} [Fintype ι] (p : ι → ℝ)

theorem support_card_pos (hs : ∑ i, p i = 1) :
    0 < (Fintype.card {i // p i ≠ 0} : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩)

theorem sum_rpow_pos (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (a : ℝ) :
    0 < ∑ i, p i ^ a := by
  obtain ⟨i, hi, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hp j) a)
    ⟨i, hi, Real.rpow_pos_of_pos (lt_of_le_of_ne (hp i) hpi.symm) a⟩

private theorem sum_rpow_support {a : ℝ} (ha : 0 < a) :
    ∑ i with p i ≠ 0, p i ^ a = ∑ i, p i ^ a :=
  Finset.sum_filter_of_ne fun i _ h hi => h (by rw [hi, Real.zero_rpow ha.ne'])

/-- Convex orders have power sum at least that of the uniform distribution. -/
theorem support_card_rpow_le_sum_rpow (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a : ℝ} (ha : 1 ≤ a) :
    (Fintype.card {i // p i ≠ 0} : ℝ) ^ (1 - a) ≤ ∑ i, p i ^ a := by
  have hd := support_card_pos p hs
  rw [Fintype.card_subtype] at hd ⊢
  have hj := (convexOn_rpow ha).map_centerMass_le
    (w := fun _ : ι => (1 : ℝ)) (t := Finset.univ.filter fun i => p i ≠ 0) (p := p)
    (fun _ _ => zero_le_one) (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hd)
    (fun i _ => hp i)
  simp only [Finset.centerMass, Function.comp_apply, one_mul, smul_eq_mul, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_filter_ne_zero, hs, sum_rpow_support p (zero_lt_one.trans_le ha)]
    at hj
  rw [Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv, ← Real.inv_rpow hd.le]
  exact (le_inv_mul_iff₀ hd).mp hj

/-- Concave positive orders have power sum at most that of the uniform distribution. -/
theorem sum_rpow_le_support_card_rpow (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∑ i, p i ^ a ≤ (Fintype.card {i // p i ≠ 0} : ℝ) ^ (1 - a) := by
  have hd := support_card_pos p hs
  rw [Fintype.card_subtype] at hd ⊢
  have hj := (Real.concaveOn_rpow ha.le ha₁).le_map_centerMass
    (w := fun _ : ι => (1 : ℝ)) (t := Finset.univ.filter fun i => p i ≠ 0) (p := p)
    (fun _ _ => zero_le_one) (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hd)
    (fun i _ => hp i)
  simp only [Finset.centerMass, Function.comp_apply, one_mul, smul_eq_mul, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_filter_ne_zero, hs, sum_rpow_support p ha] at hj
  rw [Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv, ← Real.inv_rpow hd.le]
  exact (inv_mul_le_iff₀ hd).mp hj

/-- The entropy of every positive order other than one is bounded by log support. -/
theorem log_sum_rpow_div_le_log_support_card (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) :
    Real.log (∑ i, p i ^ a) / (1 - a) ≤ Real.log (Fintype.card {i // p i ≠ 0}) := by
  have hd := support_card_pos p hs
  rcases lt_or_gt_of_ne ha₁ with h | h
  · rw [div_le_iff₀ (sub_pos.mpr h), mul_comm, ← Real.log_rpow hd]
    exact Real.log_le_log (sum_rpow_pos p hp hs a) (sum_rpow_le_support_card_rpow p hp hs ha h.le)
  · rw [div_le_iff_of_neg (sub_neg.mpr h), mul_comm, ← Real.log_rpow hd]
    exact Real.log_le_log (Real.rpow_pos_of_pos hd _) (support_card_rpow_le_sum_rpow p hp hs h.le)

/-- Jensen's inequality for the reciprocal weights gives the Shannon endpoint. -/
theorem neg_sum_mul_log_le_log_support_card (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    -(∑ i, p i * Real.log (p i)) ≤ Real.log (Fintype.card {i // p i ≠ 0}) := by
  let s := Finset.univ.filter fun i => p i ≠ 0
  have hn (i : ι) (hi : i ∈ s) : p i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := p)
    (p := fun i => (p i)⁻¹)
    (fun i _ => hp i) ((Finset.sum_filter_ne_zero _).trans hs)
    (fun i hi => inv_pos.mpr (lt_of_le_of_ne (hp i) (hn i hi).symm))
  have hrec : ∑ i ∈ s, p i * (p i)⁻¹ = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => mul_inv_cancel₀ (hn i hi))]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlog : ∑ i ∈ s, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) :=
    Finset.sum_filter_of_ne fun i _ h hi => h (by rw [hi, zero_mul])
  rw [Fintype.card_subtype]
  simpa only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib, hlog, hrec] using hj

end Delayed.Proof

end

section

/- Delayed.Proof.Twist -/
/-!
# Controlled changes of basis on sample blocks

The Kraus word determines a unitary acting on the data rows. Removing
it and pairing the two words site by site gives a matrix-valued function
on samples. This change of coordinates preserves the trace pairing.
-/

open scoped Matrix

namespace Delayed.Proof

variable {I F K d : Type} [Fintype d] [DecidableEq d]
  (U : (I → K) → unitary (Matrix d d ℂ))

local notation "Mat" => Matrix ((I → F) × d) ((I → K) × d) ℂ
local notation "Blocks" => (I → F × K) → Matrix d d ℂ

noncomputable def untwist (X : Mat) (x : I → F × K) : Matrix d d ℂ :=
  (U (fun j => (x j).2)).valᴴ *
    X.submatrix (Prod.mk (fun j => (x j).1)) (Prod.mk (fun j => (x j).2))

noncomputable def twist (A : Blocks) : Mat :=
  Matrix.of fun p q => ((U q.1).val * A (fun j => (p.1 j, q.1 j))) p.2 q.2

theorem twist_block (A : Blocks) (f : I → F) (k : I → K) :
    (twist U A).submatrix (Prod.mk f) (Prod.mk k) =
      (U k).val * A (fun j => (f j, k j)) := rfl

theorem untwist_twist (A : Blocks) : untwist U (twist U A) = A := by
  funext x
  rw [untwist, twist_block, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul]

theorem twist_untwist (X : Mat) : twist U (untwist U X) = X := by
  ext ⟨f,r⟩ ⟨k,t⟩ : 1
  have hu : (U k).val * (U k).valᴴ = 1 := Unitary.coe_mul_star_self (U k)
  change ((U k).val * ((U k).valᴴ * X.submatrix (Prod.mk f) (Prod.mk k))) r t = _
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rfl

theorem untwist_add (X Y : Mat) : untwist U (X + Y) = untwist U X + untwist U Y := by
  funext x
  simp only [Pi.add_apply, untwist, Matrix.submatrix_add, Matrix.mul_add]

theorem untwist_smul (c : ℂ) (X : Mat) : untwist U (c • X) = c • untwist U X := by
  funext x
  simp only [Pi.smul_apply, untwist, Matrix.submatrix_smul, Matrix.mul_smul]

theorem twist_add (A B : Blocks) : twist U (A + B) = twist U A + twist U B := by
  ext p q : 1
  simp only [twist, Pi.add_apply, Matrix.mul_add, Matrix.of_apply, Matrix.add_apply]

theorem twist_smul (c : ℂ) (A : Blocks) : twist U (c • A) = c • twist U A := by
  ext p q : 1
  simp only [twist, Pi.smul_apply, Matrix.mul_smul, Matrix.of_apply, Matrix.smul_apply]

private theorem unitary_block_trace (T : unitary (Matrix d d ℂ)) (X Y : Matrix d d ℂ) :
    (X * Yᴴ).trace = ∑ r, ∑ t, (T.valᴴ * X) r t * star ((T.valᴴ * Y) r t) := by
  have h : (T.valᴴ * X * (T.valᴴ * Y)ᴴ).trace = (X * Yᴴ).trace := by
    have ht : T.val * T.valᴴ = 1 := Unitary.coe_mul_star_self T
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ T.val]
    simp only [← Matrix.mul_assoc, ht, Matrix.one_mul]
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem untwist_trace [Fintype I] [DecidableEq I] [Fintype F] [Fintype K] (X Y : Mat) :
    (X * Yᴴ).trace = ∑ r, ∑ t, ∑ x, untwist U X x r t * star (untwist U Y x r t) := by
  let E := Equiv.arrowProdEquivProdArrow I (fun _ => F) (fun _ => K)
  let B (M : Mat) (a : (I → F) × (I → K)) := M.submatrix (Prod.mk a.1) (Prod.mk a.2)
  have blocks : (X * Yᴴ).trace = ∑ a, (B X a * (B Y a)ᴴ).trace := by
    simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have step (x : I → F × K) :
      (B X (E x) * (B Y (E x))ᴴ).trace =
        ∑ r, ∑ t, untwist U X x r t * star (untwist U Y x r t) :=
    unitary_block_trace (U (E x).2) _ _
  rw [blocks, ← E.sum_comp]
  simp_rw [step]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Delayed.Proof

end

section

/- Delayed.Proof.SiteAverage -/
/-!
# Projection onto a prescribed vector at one site

Once a site has been visited, its dependence is proportional to the
corresponding weight. This property survives updates at every other
site, so a covering list gives the product vector in any order.
-/

open Finset Function

namespace Delayed.Proof

variable {I A : Type} [DecidableEq I] [Fintype A]

noncomputable def siteAverage (w : A → ℝ) (i : I) (f : (I → A) → ℂ) (x : I → A) : ℂ :=
  (w (x i) : ℂ) * ∑ a, (w a : ℂ) * f (update x i a)

theorem siteAverage_add (w : A → ℝ) (i : I) (f g : (I → A) → ℂ) :
    siteAverage w i (f + g) = siteAverage w i f + siteAverage w i g := by
  funext x
  simp only [siteAverage, Pi.add_apply, mul_add, sum_add_distrib]

theorem siteAverage_smul (w : A → ℝ) (i : I) (c : ℂ) (f : (I → A) → ℂ) :
    siteAverage w i (c • f) = c • siteAverage w i f := by
  funext x
  simp only [siteAverage, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]

private theorem fixed_of_slices (w : A → ℝ) (h : ∑ a, w a ^ 2 = 1)
    (i : I) (f : (I → A) → ℂ)
    (hf : ∀ x, ∃ c : ℂ, ∀ a, f (update x i a) = (w a : ℂ) * c) :
    siteAverage w i f = f := by
  have hw : ∑ a, (w a : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one]
      using congrArg Complex.ofReal h
  funext x
  obtain ⟨c, hc⟩ := hf x
  have hx : f x = (w (x i) : ℂ) * c := by simpa using hc (x i)
  simp only [siteAverage, hc, ← mul_assoc, ← sq, ← sum_mul, hw, one_mul, hx]

theorem siteAverage_idem (w : A → ℝ) (h : ∑ a, w a ^ 2 = 1) (i : I)
    (f : (I → A) → ℂ) : siteAverage w i (siteAverage w i f) = siteAverage w i f := by
  apply fixed_of_slices w h
  intro x
  refine ⟨∑ b, (w b : ℂ) * f (update x i b), fun a => ?_⟩
  simp only [siteAverage, update_self, update_idem]

variable [Fintype I]

theorem siteAverage_adjoint (w : A → ℝ) (i : I) (f g : (I → A) → ℂ) :
    ∑ x, siteAverage w i f x * star (g x) =
    ∑ x, f x * star (siteAverage w i g x) := by
  let swap (v : (I → A) × A) := (update v.1 i v.2, v.1 i)
  have inv : Involutive swap := by
    intro v
    simp [swap]
  let E : ((I → A) × A) ≃ ((I → A) × A) := ⟨swap, swap, inv, inv⟩
  let term (v : (I → A) × A) :=
    f v.1 * (star (g (update v.1 i v.2)) * (w v.2 : ℂ) * (w (v.1 i) : ℂ))
  have hs := E.sum_comp term
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  have real_star (a : A) : star (w a : ℂ) = (w a : ℂ) := by simp [Complex.star_def]
  simp only [siteAverage, star_mul, star_sum, real_star, mul_sum, sum_mul]
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  have app (u) : E u = swap u := rfl
  simp only [app, swap, term, update_idem, update_self, update_eq_self]
  ac_rfl

theorem siteAverage_fixed (w : A → ℝ) (h : ∑ a, w a ^ 2 = 1) (i : I) (c : ℂ) :
    siteAverage w i (fun x => (∏ j, (w (x j) : ℂ)) * c) =
      (fun x => (∏ j, (w (x j) : ℂ)) * c) := by
  apply fixed_of_slices w h
  intro x
  refine ⟨(∏ j ∈ univ.erase i, (w (x j) : ℂ)) * c, fun a => ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ i), update_self, mul_assoc]
  congr 2
  exact prod_congr rfl (fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])

omit [Fintype I] in
private theorem fold_update (w : A → ℝ) (l : List I) (f : (I → A) → ℂ)
    (j : I) (hj : j ∈ l) (a : A) (x : I → A) :
    let F := l.foldr (fun i g => siteAverage w i g) f
    (w a : ℂ) * F x = (w (x j) : ℂ) * F (update x j a) := by
  induction l generalizing x with
  | nil => simp at hj
  | cons i l ih =>
    by_cases hij : i = j
    · subst i
      simp only [List.foldr_cons, siteAverage, update_self, update_idem]
      exact mul_left_comm _ _ _
    · have hmem : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      simp only [List.foldr_cons, siteAverage, update_of_ne hij]
      rw [mul_left_comm (w a : ℂ), mul_left_comm (w (x j) : ℂ)]
      congr 1
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [mul_left_comm (w a : ℂ), mul_left_comm (w (x j) : ℂ)]
      have ht := ih hmem (update x i b)
      rw [update_of_ne (Ne.symm hij), update_comm hij] at ht
      exact congrArg ((w b : ℂ) * ·) ht

theorem siteAverage_range (w : A → ℝ) (h : ∑ a, w a ^ 2 = 1)
    (l : List I) (hl : ∀ j, j ∈ l) (f : (I → A) → ℂ) :
    ∃ c : ℂ, ∀ x, (l.foldr (fun i g => siteAverage w i g) f) x =
      (∏ j, (w (x j) : ℂ)) * c := by
  have nz : ∃ a, w a ≠ 0 := by
    by_contra! hz
    simp [hz] at h
  obtain ⟨a, ha⟩ := nz
  have hca : (w a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let F := l.foldr (fun i g => siteAverage w i g) f
  refine ⟨F (fun _ => a) / (w a : ℂ) ^ Fintype.card I, fun x => ?_⟩
  let X (s : Finset I) (j : I) := if j ∈ s then x j else a
  have partial_prod (s : Finset I) :
      (w a : ℂ) ^ s.card * F (X s) =
        (∏ j ∈ s, (w (x j) : ℂ)) * F (fun _ => a) := by
    induction s using Finset.induction_on with
    | empty => simp [X]
    | @insert i s hi ih =>
      have xi : X (insert i s) i = x i := by simp [X]
      have xu : update (X (insert i s)) i a = X s := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [update_self]
          simp [X, hi]
        · rw [update_of_ne hj]
          simp [X, hj]
      have step : (w a : ℂ) * F (X (insert i s)) =
          (w (X (insert i s) i) : ℂ) * F (update (X (insert i s)) i a) :=
        fold_update w l f i (hl i) a _
      rw [card_insert_of_notMem hi, prod_insert hi, pow_succ, mul_assoc, step,
        xi, xu, mul_left_comm, ih, mul_assoc]
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ hca), mul_comm]
  simpa [X] using partial_prod univ

end Delayed.Proof

end

section

/- Delayed.Proof.SiteContraction -/
/-!
# A single term of a controlled site projection

Updating a fixed coordinate is injective on each slice where that
coordinate is prescribed. Thus the row selector, even with phases and
a unitary on the data register, has a diagonal projection as its Gram
matrix. Applying the selector on either side is contractive.
-/

noncomputable section
namespace Delayed.Proof

open Finset Function
open scoped Matrix Matrix.Norms.L2Operator

variable {I F K d : Type} [DecidableEq I] [DecidableEq F] [DecidableEq K]
  [Fintype d] [DecidableEq d]

def siteTerm (i : I) (x y : F) (u v : K) (U : unitary (Matrix d d ℂ)) (c : (I → K) → ℂ)
    (X : Matrix ((I → F) × d) ((I → K) × d) ℂ) : Matrix ((I → F) × d) ((I → K) × d) ℂ :=
  Matrix.of fun a b => if a.1 i = x ∧ b.1 i = u then
    c b.1 * ∑ s, U.val a.2 s * X (update a.1 i y, s) (update b.1 i v, b.2) else 0

theorem siteTerm_apply (i : I) (x y : F) (u v : K) (U : unitary (Matrix d d ℂ))
    (c : (I → K) → ℂ) (X : Matrix ((I → F) × d) ((I → K) × d) ℂ)
    (f : I → F) (r : d) (k : I → K) (t : d) :
    siteTerm i x y u v U c X (f,r) (k,t) =
      if f i = x ∧ k i = u then c k * ∑ s, U.val r s * X (update f i y,s) (update k i v,t)
      else 0 := rfl

variable [Fintype I]

private def siteRows (i : I) (x y : F) (U : unitary (Matrix d d ℂ)) (c : (I → F) → ℂ) :
    Matrix ((I → F) × d) ((I → F) × d) ℂ :=
  Matrix.of fun a b => if a.1 i = x ∧ b.1 = update a.1 i y then c a.1 * U.val a.2 b.2 else 0

variable [Fintype F]

private theorem siteRows_mul {B : Type} (i : I) (x y : F) (U : unitary (Matrix d d ℂ))
    (c : (I → F) → ℂ) (X : Matrix ((I → F) × d) B ℂ) (f : I → F) (r : d) (b : B) :
    (siteRows i x y U c * X) (f,r) b =
      if f i = x then c f * ∑ s, U.val r s * X (update f i y,s) b else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hf : f i = x
  · rw [sum_eq_single (update f i y)]
    · simp [siteRows, hf, mul_sum, mul_assoc]
    · intro g _ hg
      simp [siteRows, hg]
    · simp
  · simp [siteRows, hf]

private theorem siteRows_gram (i : I) (x y : F) (U : unitary (Matrix d d ℂ))
    (c : (I → F) → ℂ) (hc : ∀ f, Complex.normSq (c f) = 1) :
    siteRows i x y U c * (siteRows i x y U c)ᴴ =
      Matrix.diagonal (fun a => if a.1 i = x then (1:ℂ) else 0) := by
  ext ⟨f,r⟩ ⟨g,t⟩ : 1
  rw [siteRows_mul]
  by_cases hf : f i = x
  · by_cases he : f = g
    · subst g
      have hu : ∑ s, U.val r s * star (U.val t s) = if r = t then 1 else 0 := by
        have h : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg (fun M => M r t) h
      have unit : c f * star (c f) = 1 := (Complex.mul_conj _).trans (by rw [hc, Complex.ofReal_one])
      simp only [siteRows, Matrix.conjTranspose_apply, Matrix.of_apply, hf, if_true,
        star_mul, ← mul_assoc, ← sum_mul, hu, Matrix.diagonal_apply, Prod.mk.injEq, true_and]
      by_cases h : r = t <;> simp only [h, if_true, if_false, mul_one, mul_zero, zero_mul, unit]
    · have miss : ¬(g i = x ∧ update f i y = update g i y) := by
        rintro ⟨hg, eq⟩
        apply he
        funext j
        by_cases h : j = i
        · rw [h, hf, hg]
        · simpa [update_of_ne h] using congrFun eq j
      simp [siteRows, Matrix.conjTranspose_apply, miss, he]
  · simp [hf, Matrix.diagonal_apply]

private theorem siteRows_norm (i : I) (x y : F) (U : unitary (Matrix d d ℂ))
    (c : (I → F) → ℂ) (hc : ∀ f, Complex.normSq (c f) = 1) :
    ‖siteRows i x y U c‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, one_pow, ← Matrix.l2_opNorm_conjTranspose (siteRows i x y U c),
    ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_conjTranspose,
    siteRows_gram i x y U c hc, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  split <;> simp

private theorem siteRows_right {B : Type} (i : I) (x y : F) (c : (I → F) → ℂ)
    (X : Matrix B ((I → F) × d) ℂ) (b : B) (f : I → F) (r : d) :
    (X * (siteRows i x y (1 : unitary (Matrix d d ℂ)) (fun g => star (c g)))ᴴ) b (f,r) =
      if f i = x then c f * X b (update f i y,r) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hf : f i = x
  · rw [sum_eq_single (update f i y)]
    · rw [sum_eq_single r]
      · simp [siteRows, Matrix.conjTranspose_apply, hf, mul_comm]
      · intro t _ ht
        simp [siteRows, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm ht]
      · simp
    · intro g _ hg
      simp [siteRows, Matrix.conjTranspose_apply, hg]
    · simp
  · simp [siteRows, Matrix.conjTranspose_apply, hf]

variable [Fintype K]

theorem siteTerm_norm_le (i : I) (x y : F) (u v : K) (U : unitary (Matrix d d ℂ))
    (c : (I → K) → ℂ) (hc : ∀ k, Complex.normSq (c k) = 1)
    (X : Matrix ((I → F) × d) ((I → K) × d) ℂ) :
    ‖siteTerm i x y u v U c X‖ ≤ ‖X‖ := by
  let A := siteRows i x y U (fun _ => 1)
  let B := siteRows i u v (1 : unitary (Matrix d d ℂ)) (fun k => star (c k))
  have ha : ‖A‖ ≤ 1 := siteRows_norm _ _ _ _ _ (by simp)
  have hb : ‖Bᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact siteRows_norm _ _ _ _ _ (fun k => (Complex.normSq_conj _).trans (hc k))
  have eq : siteTerm i x y u v U c X = A * X * Bᴴ := by
    ext ⟨f,r⟩ ⟨k,t⟩ : 1
    rw [siteTerm_apply, siteRows_right, siteRows_mul]
    by_cases hf : f i = x <;> by_cases hk : k i = u <;> simp [hf, hk]
  rw [eq]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))

end Delayed.Proof

end
end

section

/- Delayed.Proof.SiteControl -/
/-!
# Relative displacements at one site

When a single noise symbol changes, projective multiplication separates
a fixed relative unitary from a phase depending on the complete word.
-/

namespace Delayed.Proof

open scoped Matrix

variable {I K d : Type} [Fintype d] [DecidableEq d] [DecidableEq I]

def SiteControl (U : (I → K) → unitary (Matrix d d ℂ)) : Prop :=
  ∀ (i : I) (u v : K), ∃ (V : unitary (Matrix d d ℂ)) (c : (I → K) → ℂ),
    (∀ k, Complex.normSq (c k) = 1) ∧ ∀ k, k i = u →
      (U k).val * (U (Function.update k i v)).valᴴ = c k • V.val

theorem projective_siteControl {G : Type} [AddCommGroup G] (noise : K → G)
    (U0 : (I → G) → unitary (Matrix d d ℂ))
    (hU : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U0 y).val * (U0 z).val = c • (U0 (y+z)).val) :
    SiteControl (fun k => U0 (noise ∘ k)) := by
  intro i u v
  let a : I → G := Pi.single i (noise u - noise v)
  let b (k : I → K) := noise ∘ Function.update k i v
  choose c hc he using fun k => hU a (b k)
  refine ⟨U0 a, fun k => (c k)⁻¹, fun k => by rw [map_inv₀, hc, inv_one], ?_⟩
  intro k hk
  have eq : a + b k = noise ∘ k := by
    funext j
    by_cases h : j = i
    · subst j
      simp [a, b, hk]
    · simp [a, b, Pi.single_eq_of_ne h, Function.update_of_ne h]
  have hu : (U0 (b k)).val * (U0 (b k)).valᴴ = 1 := Unitary.coe_mul_star_self _
  have h := congrArg (fun M => M * (U0 (b k)).valᴴ) (he k)
  change (U0 a).val * (U0 (b k)).val * (U0 (b k)).valᴴ =
    (c k • (U0 (a + b k)).val) * (U0 (b k)).valᴴ at h
  rw [Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.smul_mul, eq] at h
  have hn : c k ≠ 0 := by
    intro hz
    simpa [hz] using hc k
  change (U0 (noise ∘ k)).val * (U0 (b k)).valᴴ = (c k)⁻¹ • (U0 a).val
  rw [h, inv_smul_smul₀ hn]

end Delayed.Proof

end

section

/- Delayed.Proof.StripBound -/
/-!
# Scalar interpolation on the unit strip

The two coefficients multiply the identity and the reflection in
`(z I + ξ R) / (z + ξ)`. The scalar three-lines bound applies after
pairing the resulting operator family with analytic test matrices.
-/

open Complex.HadamardThreeLines

namespace Delayed.Proof

variable {ξ K : ℝ}

private theorem strip_denom_lower (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    ξ ≤ ‖z + (ξ : ℂ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_left hz.1

theorem strip_denom_ne_zero (hξ : 0 < ξ) (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    z + (ξ : ℂ) ≠ 0 :=
  norm_pos_iff.mp (hξ.trans_le (strip_denom_lower z hz))

theorem strip_id_differentiable (hξ : 0 < ξ) :
    DifferentiableOn ℂ (fun z : ℂ => z / (z + (ξ : ℂ))) (verticalClosedStrip 0 1) :=
  DifferentiableOn.fun_div differentiableOn_id (differentiableOn_id.add_const _)
    (strip_denom_ne_zero hξ)

theorem strip_reflection_differentiable (hξ : 0 < ξ) :
    DifferentiableOn ℂ (fun z : ℂ => (ξ : ℂ) / (z + (ξ : ℂ))) (verticalClosedStrip 0 1) :=
  DifferentiableOn.fun_div (differentiableOn_const _) (differentiableOn_id.add_const _)
    (strip_denom_ne_zero hξ)

theorem strip_id_norm (hξ : 0 < ξ) (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖z / (z + (ξ : ℂ))‖ ≤ 1 := by
  rw [norm_div, div_le_one (hξ.trans_le (strip_denom_lower z hz)),
    Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero]
  have hr : 0 ≤ z.re := hz.1
  gcongr <;> linarith

theorem strip_reflection_norm (hξ : 0 < ξ) (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖(ξ : ℂ) / (z + (ξ : ℂ))‖ ≤ 1 := by
  have h : ξ ≤ ‖z + (ξ : ℂ)‖ := strip_denom_lower z hz
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ, div_le_one (hξ.trans_le h)]
  exact h

theorem strip_reflection_right (hξ : 0 < ξ) (z : ℂ) (hz : z.re = 1) :
    ‖(ξ : ℂ) / (z + (ξ : ℂ))‖ ≤ ξ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ]
  apply div_le_self hξ.le
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re, hz]
  exact le_add_of_nonneg_right hξ.le

/-- The factor on the kernel of a projection has unit modulus on the left boundary. -/
theorem strip_phase_left (hξ : 0 < ξ) (z : ℂ) (hz : z.re = 0) :
    ‖(z - (ξ : ℂ)) / (z + (ξ : ℂ))‖ = 1 := by
  have he : ‖z - (ξ : ℂ)‖ = ‖z + (ξ : ℂ)‖ := by
    simp [Complex.norm_def, Complex.normSq_apply, hz]
  rw [norm_div, he, div_self (norm_ne_zero_iff.mpr (strip_denom_ne_zero hξ z
    ⟨hz.ge, hz.le.trans zero_le_one⟩))]

/-- The scalar estimate for `s` factors at width one. The boundary hypotheses
are pointwise, and the boundedness hypothesis covers the entire closed strip. -/
theorem strip_bound (s : ℕ) (hξ : 0 < ξ) (hξ' : ξ < 1) (hK : 0 ≤ K) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1))
    (hc : ContinuousOn f (verticalClosedStrip 0 1))
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (left : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (right : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ (1 + ξ*K)^s) :
    ‖f ξ‖ ≤ Real.exp (s * ξ^2 * K) := by
  have hol : DiffContOnCl ℂ f (verticalStrip 0 1) := by
    refine ⟨hd, ?_⟩
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    exact hc
  have base : 0 < 1 + ξ*K := by positivity
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (ξ : ℂ))
    ⟨hξ.le, hξ'.le⟩ hol hb left right
  rw [Real.one_rpow, one_mul, Complex.ofReal_re,
    Real.rpow_def_of_pos (pow_pos base s), Real.log_pow] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (s : ℝ) * (ξ*K) * ξ := by
      have hl : Real.log (1 + ξ*K) ≤ ξ*K := by
        simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos base
      gcongr
    _ = _ := by ring

end Delayed.Proof

end

section

/- Delayed.Proof.StripFlow -/
/-!
# Bounded analytic matrix families on the unit strip

The scalar hypotheses of the three-lines theorem are stable under finite
sums and products. Entrywise application gives the same closure for
rectangular matrix products and fixed linear transformations.
-/

open Complex.HadamardThreeLines

namespace Delayed.Proof

def StripScalar (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (verticalStrip 0 1) ∧
  ContinuousOn f (verticalClosedStrip 0 1) ∧
  BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1)

variable {f g : ℂ → ℂ}

theorem stripScalar_const (c : ℂ) : StripScalar (fun _ => c) := by
  refine ⟨differentiableOn_const _, continuousOn_const, ‖c‖, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact le_rfl

theorem stripScalar_add (hf : StripScalar f) (hg : StripScalar g) :
    StripScalar (fun z => f z + g z) := by
  obtain ⟨df, cf, a, ha⟩ := hf
  obtain ⟨dg, cg, b, hb⟩ := hg
  refine ⟨df.add dg, cf.add cg, a + b, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (norm_add_le (f z) (g z)).trans
    (add_le_add (ha ⟨z, hz, rfl⟩) (hb ⟨z, hz, rfl⟩))

theorem stripScalar_mul (hf : StripScalar f) (hg : StripScalar g) :
    StripScalar (fun z => f z * g z) := by
  obtain ⟨df, cf, a, ha⟩ := hf
  obtain ⟨dg, cg, b, hb⟩ := hg
  refine ⟨df.mul dg, cf.mul cg, a * b, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hfa : ‖f z‖ ≤ a := ha ⟨z, hz, rfl⟩
  have hgb : ‖g z‖ ≤ b := hb ⟨z, hz, rfl⟩
  exact (norm_mul_le _ _).trans (mul_le_mul hfa hgb (norm_nonneg _) ((norm_nonneg _).trans hfa))

theorem stripScalar_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, StripScalar (u i)) :
    StripScalar (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stripScalar_const 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact stripScalar_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem stripScalar_sum {ι : Type*} [Fintype ι] (u : ι → ℂ → ℂ)
    (h : ∀ i, StripScalar (u i)) : StripScalar (fun z => ∑ i, u i z) :=
  stripScalar_finset_sum Finset.univ u (fun i _ => h i)

theorem stripScalar_of_differentiableOn
    (hd : DifferentiableOn ℂ f (verticalClosedStrip 0 1))
    (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ 1) : StripScalar f := by
  refine ⟨hd.mono (fun _ hz => ⟨hz.1.le, hz.2.le⟩), hd.continuousOn, 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hb z hz

theorem stripScalar_of_differentiable (hd : Differentiable ℂ f)
    (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ 1) : StripScalar f :=
  stripScalar_of_differentiableOn hd.differentiableOn hb

theorem stripScalar_id {ξ : ℝ} (hξ : 0 < ξ) :
    StripScalar (fun z : ℂ => z / (z + (ξ : ℂ))) :=
  stripScalar_of_differentiableOn (strip_id_differentiable hξ) (strip_id_norm hξ)

theorem stripScalar_reflection {ξ : ℝ} (hξ : 0 < ξ) :
    StripScalar (fun z : ℂ => (ξ : ℂ) / (z + (ξ : ℂ))) :=
  stripScalar_of_differentiableOn (strip_reflection_differentiable hξ)
    (strip_reflection_norm hξ)

variable {d e a b : Type*}

def StripFlow (X : ℂ → Matrix d e ℂ) : Prop :=
  ∀ i j, StripScalar (fun z => X z i j)

variable {X Y : ℂ → Matrix d e ℂ}

theorem stripFlow_const (A : Matrix d e ℂ) : StripFlow (fun _ => A) :=
  fun i j => stripScalar_const (A i j)

theorem stripFlow_diagonal [DecidableEq d] (x : ℂ → d → ℂ)
    (hx : ∀ i, StripScalar (fun z => x z i)) :
    StripFlow (fun z => Matrix.diagonal (x z)) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact hx i
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact stripScalar_const 0

theorem stripFlow_add (hX : StripFlow X) (hY : StripFlow Y) :
    StripFlow (fun z => X z + Y z) :=
  fun i j => stripScalar_add (hX i j) (hY i j)

theorem stripFlow_smul (hf : StripScalar f) (hX : StripFlow X) :
    StripFlow (fun z => f z • X z) :=
  fun i j => stripScalar_mul hf (hX i j)

theorem stripFlow_mul [Fintype e] {Z : ℂ → Matrix e a ℂ}
    (hX : StripFlow X) (hZ : StripFlow Z) : StripFlow (fun z => X z * Z z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact stripScalar_sum (fun k z => X z i k * Z z k j)
    (fun k => stripScalar_mul (hX i k) (hZ k j))

theorem stripFlow_trace [Fintype d] {Z : ℂ → Matrix d d ℂ} (hZ : StripFlow Z) :
    StripScalar (fun z => (Z z).trace) :=
  stripScalar_sum (fun i z => Z z i i) (fun i => hZ i i)

theorem stripFlow_linear [Fintype d] [Fintype e] (T : Matrix d e ℂ →ₗ[ℂ] Matrix a b ℂ)
    (hX : StripFlow X) : StripFlow (fun z => T (X z)) := by
  classical
  intro i j
  have expansion (z : ℂ) :
      T (X z) i j = ∑ k, ∑ l, X z k l * T (Matrix.single k l 1) i j := by
    have hx : X z = ∑ k, ∑ l, X z k l • Matrix.single k l (1 : ℂ) := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (X z)
    rw [congrArg (fun A => T A i j) hx]
    simp only [map_sum, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [expansion]
  exact stripScalar_sum (fun k z => ∑ l, X z k l * T (Matrix.single k l 1) i j)
    (fun k => stripScalar_sum (fun l z => X z k l * T (Matrix.single k l 1) i j)
      (fun l => stripScalar_mul (hX k l) (stripScalar_const _)))

end Delayed.Proof

end

section

/- Delayed.Proof.TraceLength -/
/-!
# Hilbert–Schmidt length for rectangular matrices

Keep the operator norm notation for the boundary at real part one.
The length used on the imaginary axis is a separate real expression.
-/

set_option autoImplicit false
open scoped Matrix
open Finset
namespace Delayed.Proof

variable {d e : Type} [Fintype d] [Fintype e]

noncomputable def traceLength (X : Matrix d e ℂ) : ℝ :=
  Real.sqrt (X * Xᴴ).trace.re

theorem gram_trace (X : Matrix d e ℂ) :
    (X * Xᴴ).trace = ((∑ k : d × e, ‖X k.1 k.2‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_sum]

theorem traceLength_entries (X : Matrix d e ℂ) :
    traceLength X = Real.sqrt (∑ k : d × e, ‖X k.1 k.2‖ ^ 2) := by
  rw [traceLength, gram_trace, Complex.ofReal_re]

theorem traceLength_square (X : Matrix d e ℂ) :
    (X * Xᴴ).trace = ((traceLength X : ℂ) ^ 2) := by
  rw [traceLength_entries, gram_trace, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]

theorem traceLength_unit {X : Matrix d e ℂ} (h : (X * Xᴴ).trace = 1) :
    traceLength X = 1 := by
  rw [traceLength, h, Complex.one_re, Real.sqrt_one]

theorem traceLength_cauchy (X Y : Matrix d e ℂ) :
    ‖(X * Yᴴ).trace‖ ≤ traceLength X * traceLength Y := by
  rw [traceLength_entries, traceLength_entries]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun k : d × e => ‖X k.1 k.2‖) (fun k => ‖Y k.1 k.2‖))
  have he : (X * Yᴴ).trace = ∑ k : d × e, X k.1 k.2 * star (Y k.1 k.2) := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [he]
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem traceLength_normalize (X : Matrix d e ℂ) (h : 0 < traceLength X) :
    let Y := (traceLength X : ℂ)⁻¹ • X
    (Y * Yᴴ).trace = 1 ∧ X = (traceLength X : ℂ) • Y := by
  have ht : (traceLength X : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  intro Y
  constructor
  · simp only [Y, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, traceLength_square]
    field_simp
  · exact (smul_inv_smul₀ ht X).symm

end Delayed.Proof

end

section

/- Delayed.Proof.StripProjection -/
/-!
# A single factor on the strip

A self-adjoint linear projection acts on rectangular matrices. A bound
in operator norm suffices for the right edge since the projection can
be moved to the opposite side of the trace pairing.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator
namespace Delayed.Proof

variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
local notation "Mat" => Matrix d e ℂ

structure StripProjection (P : Mat →ₗ[ℂ] Mat) (L : ℝ) : Prop where
  idem : ∀ X, P (P X) = P X
  adj : ∀ X Y, (P X * Yᴴ).trace = (X * (P Y)ᴴ).trace
  bound : ∀ X, ‖P X‖ ≤ L * ‖X‖

noncomputable def stripFactor (P : Mat →ₗ[ℂ] Mat) (ξ : ℝ) (z : ℂ) (X : Mat) : Mat :=
  (z / (z + ξ)) • X + ((ξ:ℂ) / (z + ξ)) • ((2:ℂ) • P X - X)

variable {ξ L : ℝ}

omit [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] in
theorem strip_factor_split (P : Mat →ₗ[ℂ] Mat) (ξ : ℝ) (z : ℂ) (hz : z + ξ ≠ 0) (X : Mat) :
    stripFactor P ξ z X = P X + ((z - ξ)/(z + ξ)) • (X - P X) := by
  have h : z/(z+ξ) + (ξ:ℂ)/(z+ξ) = 1 := by rw [← add_div, div_self hz]
  rw [stripFactor, sub_div]
  calc
    _ = (z/(z+ξ) + (ξ:ℂ)/(z+ξ)) • P X +
        (z/(z+ξ) - (ξ:ℂ)/(z+ξ)) • (X - P X) := by module
    _ = _ := by rw [h, one_smul]

omit [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] in
theorem strip_factor_center (P : Mat →ₗ[ℂ] Mat) (hξ : 0 < ξ) (X : Mat) :
    stripFactor P ξ ξ X = P X := by
  have h : (ξ:ℂ) + ξ ≠ 0 := by exact_mod_cast (add_pos hξ hξ).ne'
  rw [strip_factor_split P ξ _ h, sub_self, zero_div, zero_smul, add_zero]

omit [DecidableEq d] [DecidableEq e] in
private theorem gram_add_phase (X Y : Mat) (h : (X * Yᴴ).trace = 0) (h' : (Y * Xᴴ).trace = 0)
    (c : ℂ) (hc : ‖c‖ = 1) :
    ((X + c • Y) * (X + c • Y)ᴴ).trace = (X * Xᴴ).trace + (Y * Yᴴ).trace := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    h, h', mul_zero, zero_add, add_zero, ← mul_assoc, Complex.star_def]
  rw [mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc,
    one_pow, Complex.ofReal_one, one_mul]

omit [DecidableEq d] in
theorem strip_factor_left {P : Mat →ₗ[ℂ] Mat} (hP : StripProjection P L) (hξ : 0 < ξ) (z : ℂ) (hz : z.re = 0)
    (X : Mat) : traceLength (stripFactor P ξ z X) = traceLength X := by
  have nz := strip_denom_ne_zero hξ z ⟨hz.ge, hz.le.trans zero_le_one⟩
  have h : (P X * (X - P X)ᴴ).trace = 0 := by
    rw [hP.adj, map_sub, hP.idem, sub_self, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero]
  have h' : ((X - P X) * (P X)ᴴ).trace = 0 := by
    rw [← hP.adj, map_sub, hP.idem, sub_self, Matrix.zero_mul, Matrix.trace_zero]
  have g := gram_add_phase _ _ h h' 1 (norm_one)
  rw [one_smul, show P X + (X - P X) = X by abel] at g
  rw [strip_factor_split P ξ z nz, traceLength, gram_add_phase _ _ h h' _ (strip_phase_left hξ z hz),
    ← g, traceLength]

end Delayed.Proof

end

section

/- Delayed.Proof.StripRight -/
/-!
# The right boundary of one analytic projection factor

The norm bound propagates by testing against an arbitrary rectangular
matrix on the opposite side. Self-adjointness permits us to use only the
operator norm of the projected test matrix.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator
namespace Delayed.Proof

variable {d e : Type} [Fintype d] [Fintype e]
local notation "Mat" => Matrix d e ℂ

theorem strip_factor_flow (P : Mat →ₗ[ℂ] Mat) {ξ : ℝ} (hξ : 0 < ξ)
    {X : ℂ → Mat} (hX : StripFlow X) :
    StripFlow (fun z => stripFactor P ξ z (X z)) := by
  let R : Mat →ₗ[ℂ] Mat := (2:ℂ) • P - LinearMap.id
  exact stripFlow_add (stripFlow_smul (stripScalar_id hξ) hX)
    (stripFlow_smul (stripScalar_reflection hξ) (stripFlow_linear R hX))

variable [DecidableEq d] [DecidableEq e] {L ξ C : ℝ}

theorem strip_factor_right {P : Mat →ₗ[ℂ] Mat} (hP : StripProjection P L) (hξ : 0 < ξ)
    (z : ℂ) (hz : z.re = 1) {X : Mat} (hC : 0 ≤ C)
    (hX : ∀ D : Matrix e d ℂ, ‖(X * D).trace‖ ≤ C * ‖D‖) (D : Matrix e d ℂ) :
    ‖(stripFactor P ξ z X * D).trace‖ ≤ (1+ξ*(1+2*L)) * C * ‖D‖ := by
  have hp : ‖(P X * D).trace‖ ≤ C * (L * ‖D‖) := by
    have he : (P X * D).trace = (X * (P Dᴴ)ᴴ).trace := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hP.adj X Dᴴ
    rw [he]
    refine (hX _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa only [Matrix.l2_opNorm_conjTranspose] using hP.bound Dᴴ
  have hr : ‖(((2:ℂ) • P X - X) * D).trace‖ ≤ (1+2*L)*C*‖D‖ := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
      (hX D)).trans_eq (by ring)
  rw [stripFactor, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hid := strip_id_norm hξ z ⟨by rw [hz]; norm_num, hz.le⟩
  have href := strip_reflection_right hξ z hz
  exact (add_le_add (mul_le_mul hid (hX D) (norm_nonneg _) zero_le_one)
    (mul_le_mul href hr (norm_nonneg _) hξ.le)).trans_eq (by ring)

end Delayed.Proof

end

section

/- Delayed.Proof.StripProduct -/
/-!
# Ordered products of projection factors

We use the projections in the order of a list. It suffices that every
factor fixes the original amplitude and that the full product has image
in the channel range.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator
namespace Delayed.Proof

variable {d e : Type}
local notation "Mat" => Matrix d e ℂ

noncomputable def projectList (Ps : List (Mat →ₗ[ℂ] Mat)) (X : Mat) : Mat :=
  Ps.foldr (fun P Y => P Y) X

noncomputable def stripProduct (Ps : List (Mat →ₗ[ℂ] Mat)) (ξ : ℝ) (z : ℂ) (X : Mat) : Mat :=
  Ps.foldr (fun P Y => stripFactor P ξ z Y) X

variable {ξ L : ℝ}

theorem strip_product_center (Ps : List (Mat →ₗ[ℂ] Mat)) (hξ : 0 < ξ) (X : Mat) :
    stripProduct Ps ξ ξ X = projectList Ps X := by
  unfold stripProduct projectList
  simp_rw [strip_factor_center _ hξ]

variable [Fintype d] [Fintype e]

theorem strip_product_flow (Ps : List (Mat →ₗ[ℂ] Mat)) (hξ : 0 < ξ) {X : ℂ → Mat} (hX : StripFlow X) :
    StripFlow (fun z => stripProduct Ps ξ z (X z)) := by
  induction Ps with
  | nil => exact hX
  | cons P Ps ih => exact strip_factor_flow P hξ ih

variable [DecidableEq d] [DecidableEq e]

omit [DecidableEq d] in
theorem strip_product_pair (Ps : List (Mat →ₗ[ℂ] Mat)) (hp : ∀ P ∈ Ps, StripProjection P L)
    (Y : Mat) (hy : ∀ P ∈ Ps, P Y = Y) (X : Mat) :
    (projectList Ps X * Yᴴ).trace = (X * Yᴴ).trace := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    change (P (projectList Ps X) * Yᴴ).trace = _
    rw [(hp P (by simp)).adj, hy P (by simp)]
    exact ih (fun Q h => hp Q (List.mem_cons_of_mem _ h))
      (fun Q h => hy Q (List.mem_cons_of_mem _ h))

omit [DecidableEq d] in
theorem strip_product_left (Ps : List (Mat →ₗ[ℂ] Mat)) (hp : ∀ P ∈ Ps, StripProjection P L) (hξ : 0 < ξ)
    (z : ℂ) (hz : z.re = 0) (X : Mat) :
    traceLength (stripProduct Ps ξ z X) = traceLength X := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    exact (strip_factor_left (hp P (by simp)) hξ z hz (stripProduct Ps ξ z X)).trans
      (ih (fun Q h => hp Q (List.mem_cons_of_mem _ h)))

theorem strip_product_right (Ps : List (Mat →ₗ[ℂ] Mat)) (hp : ∀ P ∈ Ps, StripProjection P L) (hL : 0 ≤ L)
    (hξ : 0 < ξ) (z : ℂ) (hz : z.re = 1) {X : Mat}
    (hX : ∀ D : Matrix e d ℂ, ‖(X * D).trace‖ ≤ ‖D‖) (D : Matrix e d ℂ) :
    ‖(stripProduct Ps ξ z X * D).trace‖ ≤ (1+ξ*(1+2*L))^Ps.length * ‖D‖ := by
  induction Ps generalizing D with
  | nil => simpa only [stripProduct, List.foldr_nil, List.length_nil, pow_zero, one_mul] using hX D
  | cons P Ps ih =>
    rw [List.length_cons, pow_succ']
    exact strip_factor_right (hp P (by simp)) hξ z hz (by positivity)
      (ih (fun Q h => hp Q (List.mem_cons_of_mem _ h))) D

end Delayed.Proof

end

section

/- Delayed.Proof.SiteProjection -/
/-!
# Orthogonal projections for the individual mask coordinates

In untwisted coordinates the projection acts on each matrix entry by
the same scalar average. After visiting all sites the remaining matrix
is independent of the sample.
-/

set_option autoImplicit false
open scoped Matrix
namespace Delayed.Proof

variable {I F K d : Type} [DecidableEq I] [Fintype F] [Fintype K] [Fintype d] [DecidableEq d]
  (U : (I → K) → unitary (Matrix d d ℂ)) (w : F × K → ℝ)
local notation "Mat" => Matrix ((I → F) × d) ((I → K) × d) ℂ

noncomputable def siteProjection (i : I) : Mat →ₗ[ℂ] Mat where
  toFun X := twist U fun x => Matrix.of fun r t =>
    siteAverage w i (fun y => untwist U X y r t) x
  map_add' X Y := by
    rw [← twist_add, untwist_add]
    congr 1
    funext x
    ext r t : 1
    exact congrFun (siteAverage_add w i (fun y => untwist U X y r t)
      (fun y => untwist U Y y r t)) x
  map_smul' c X := by
    rw [RingHom.id_apply, ← twist_smul, untwist_smul]
    congr 1
    funext x
    ext r t : 1
    exact congrFun (siteAverage_smul w i c (fun y => untwist U X y r t)) x

theorem siteProjection_entry (i : I) (X : Mat) (x : I → F × K) (r t : d) :
    untwist U (siteProjection U w i X) x r t =
      siteAverage w i (fun y => untwist U X y r t) x := by
  simp only [siteProjection, LinearMap.coe_mk, AddHom.coe_mk, untwist_twist, Matrix.of_apply]

omit [Fintype F] [Fintype K] [DecidableEq I] in
theorem untwist_injective : Function.Injective (untwist (F := F) U) :=
  Function.LeftInverse.injective (twist_untwist U)

theorem siteProjection_idem (h : ∑ a, w a ^ 2 = 1) (i : I) (X : Mat) :
    siteProjection U w i (siteProjection U w i X) = siteProjection U w i X := by
  apply untwist_injective U
  funext x
  ext r t : 1
  simp only [siteProjection_entry, siteAverage_idem w h]

variable [Fintype I]

theorem siteProjection_adjoint (i : I) (X Y : Mat) :
    (siteProjection U w i X * Yᴴ).trace = (X * (siteProjection U w i Y)ᴴ).trace := by
  rw [untwist_trace U, untwist_trace U]
  simp only [siteProjection_entry]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    siteAverage_adjoint w i (fun x => untwist U X x r t) (fun x => untwist U Y x r t)

theorem siteProjection_fixed (h : ∑ a, w a ^ 2 = 1) (i : I) (X : Mat) (A : Matrix d d ℂ)
    (hX : ∀ x r t, untwist U X x r t = (∏ j, (w (x j) : ℂ)) * A r t) :
    siteProjection U w i X = X := by
  apply untwist_injective U
  funext x
  ext r t : 1
  simp only [siteProjection_entry, hX, siteAverage_fixed w h]

omit [Fintype I] in
theorem siteProjection_fold (l : List I) (X : Mat) (r t : d) :
    (fun x => untwist U (projectList (l.map (siteProjection U w)) X) x r t) =
      l.foldr (fun i g => siteAverage w i g) (fun x => untwist U X x r t) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ← ih]
    funext x
    exact siteProjection_entry U w i _ x r t

theorem siteProjection_range (h : ∑ a, w a ^ 2 = 1) (l : List I) (hl : ∀ j, j ∈ l) (X : Mat) :
    ∃ A : Matrix d d ℂ, ∀ x r t, untwist U (projectList (l.map (siteProjection U w)) X) x r t =
      (∏ j, (w (x j) : ℂ)) * A r t := by
  choose A hA using fun r t => siteAverage_range w h l hl (fun x => untwist U X x r t)
  refine ⟨Matrix.of A, fun x r t => ?_⟩
  exact (congrFun (siteProjection_fold U w l X r t) x).trans (hA r t x)

end Delayed.Proof

end

section

/- Delayed.Proof.SiteExpansion -/
/-!
# Decomposing a site projection into contractions

A sample change contributes a fixed relative unitary and a phase
depending on the whole sample word. The two coordinates of each
letter select the row and column slices of the corresponding term.
-/

set_option autoImplicit false
open Finset Function
open scoped Matrix Matrix.Norms.L2Operator
namespace Delayed.Proof

variable {I F K d : Type} [DecidableEq I] [Fintype F] [Fintype K] [Fintype d] [DecidableEq d]
  (U : (I → K) → unitary (Matrix d d ℂ)) (w : F × K → ℝ) (i : I)
local notation "Mat" => Matrix ((I → F) × d) ((I → K) × d) ℂ

theorem siteProjection_apply (X : Mat) (f : I → F) (r : d) (k : I → K) (t : d) :
    siteProjection U w i X (f,r) (k,t) =
    ∑ y, ((w (f i, k i) : ℂ) * (w y : ℂ)) *
      ((U k).val * (U (update k i y.2)).valᴴ *
        X.submatrix (Prod.mk (update f i y.1)) (Prod.mk (update k i y.2))) r t := by
  have eq (y : F × K) :
      update (fun j => (f j,k j)) i y = fun j => (update f i y.1 j, update k i y.2 j) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp only [update_of_ne h]
  rw [← twist_untwist U (siteProjection U w i X)]
  change ((U k).val * untwist U (siteProjection U w i X) (fun j => (f j,k j))) r t = _
  rw [Matrix.mul_apply]
  simp only [siteProjection_entry, siteAverage, eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun s _ => by unfold untwist; ac_rfl

variable [DecidableEq F] [DecidableEq K]

theorem siteProjection_expansion
    (V : K → K → unitary (Matrix d d ℂ)) (c : K → K → (I → K) → ℂ)
    (h : ∀ u v k, k i = u →
      (U k).val * (U (update k i v)).valᴴ = c u v k • (V u v).val) (X : Mat) :
    siteProjection U w i X = ∑ x, ∑ y, ((w x : ℂ) * (w y : ℂ)) •
      siteTerm i x.1 y.1 x.2 y.2 (V x.2 y.2) (c x.2 y.2) X := by
  ext ⟨f,r⟩ ⟨k,t⟩ : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, siteTerm_apply]
  rw [sum_eq_single (f i,k i)]
  · rw [siteProjection_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [h (k i) y.2 k rfl, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, if_pos ⟨rfl,rfl⟩]
    rfl
  · intro x _ hx
    have hn : ¬(f i = x.1 ∧ k i = x.2) := fun a => hx (Prod.ext a.1.symm a.2.symm)
    simp [hn]
  · simp

variable [Fintype I]

theorem siteProjection_norm (hu : SiteControl U) (hw : ∀ x, 0 ≤ w x) (X : Mat) :
    ‖siteProjection U w i X‖ ≤ (∑ x, w x)^2 * ‖X‖ := by
  choose V c hc he using hu i
  rw [siteProjection_expansion U w i V c he, sq, sum_mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw x), abs_of_nonneg (hw y)]
  exact mul_le_mul_of_nonneg_left (siteTerm_norm_le i _ _ _ _ _ _ (hc x.2 y.2) X)
    (mul_nonneg (hw x) (hw y))

theorem siteProjection_strip (hu : SiteControl U) (hw : ∀ x, 0 ≤ w x)
    (h : ∑ a, w a^2 = 1) {L : ℝ} (hL : (∑ x, w x)^2 ≤ L) :
    StripProjection (siteProjection U w i) L :=
  ⟨siteProjection_idem U w h i, siteProjection_adjoint U w i,
    fun X => (siteProjection_norm U w i hu hw X).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

end Delayed.Proof

end

section

/- Delayed.Proof.StripPower -/
/-!
# Scalar analytic powers for the strip test

Zero eigenvalues contribute the identically zero function, including on
the boundary where the real part of the exponent vanishes. At the real
interior point the two test vectors recover the required power sums.
-/

noncomputable section
namespace Delayed.Proof

def stripPower (t : ℝ) (z : ℂ) : ℂ :=
  if t = 0 then 0 else Complex.exp ((Real.log t : ℂ) * ((1 + z) / 2))

theorem stripPower_differentiable (t : ℝ) : Differentiable ℂ (stripPower t) := by
  unfold stripPower
  by_cases ht : t = 0
  · simp only [if_pos ht]
    exact differentiable_const _
  · simp only [if_neg ht]
    fun_prop

private theorem stripPower_norm_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖stripPower t z‖ = t ^ ((1 + z.re) / 2) := by
  rw [stripPower, if_neg ht.ne', Complex.norm_exp, Real.rpow_def_of_pos ht]
  simp [Complex.mul_re]

theorem stripPower_norm {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : 0 ≤ z.re) :
    ‖stripPower t z‖ = t ^ ((1 + z.re) / 2) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by positivity)]
    simp [stripPower]
  · exact stripPower_norm_pos h z

theorem stripPower_norm_le_one {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : -1 ≤ z.re) :
    ‖stripPower t z‖ ≤ 1 := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, stripPower]
  · rw [stripPower_norm_pos h z]
    exact Real.rpow_le_one ht ht' (by linarith)

theorem stripPower_real {t x : ℝ} (ht : 0 ≤ t) (hx : -1 < x) :
    stripPower t (x:ℂ) = ((t ^ ((1 + x) / 2) : ℝ) : ℂ) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
    simp [stripPower]
  · rw [stripPower, if_neg h.ne', Real.rpow_def_of_pos h, Complex.ofReal_exp]
    push_cast
    rfl

variable {d : Type*} [Fintype d] (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)

include hp hs in
theorem stripPower_law (β : ℝ) :
    let M := ∑ i, p i ^ β
    (∀ i, 0 ≤ p i ^ β / M) ∧ (∑ i, p i ^ β / M) = 1 := by
  have hm := sum_rpow_pos p hp hs β
  refine ⟨fun i => div_nonneg (Real.rpow_nonneg (hp i) β) hm.le, ?_⟩
  rw [← Finset.sum_div, div_self hm.ne']

include hp hs in
theorem stripPower_positive_sum {ξ β : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) (hβ : β = 1/(1-ξ)) :
    let M := ∑ i, p i ^ β
    (∑ i, stripPower (p i ^ β / M) (ξ:ℂ) * (Real.sqrt (p i) : ℂ)) =
      ((M ^ ((1-ξ)/2) : ℝ) : ℂ) := by
  intro M
  have hm : 0 < M := sum_rpow_pos p hp hs β
  have hb : 0 < β := hβ.symm ▸ one_div_pos.mpr (sub_pos.mpr hξ')
  have eq : β * ((1+ξ)/2) + 1/2 = β := by
    rw [hβ]
    field_simp [(sub_pos.mpr hξ').ne']
    ring
  have site (i : d) :
      stripPower (p i ^ β / M) (ξ:ℂ) * (Real.sqrt (p i) : ℂ) =
        ((p i ^ β / M ^ ((1+ξ)/2) : ℝ) : ℂ) := by
    rw [stripPower_real (div_nonneg (Real.rpow_nonneg (hp i) _) hm.le) (by linarith),
      ← Complex.ofReal_mul, Real.div_rpow (Real.rpow_nonneg (hp i) _) hm.le,
      ← Real.rpow_mul (hp i), Real.sqrt_eq_rpow, div_mul_eq_mul_div,
      ← Real.rpow_of_add_eq (hp i) hb.ne' eq]
  simp_rw [site]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, show (1-ξ)/2 = 1 - (1+ξ)/2 by ring,
    Real.rpow_sub hm, Real.rpow_one]

include hp in
theorem stripPower_negative_sum {ξ : ℝ} (hξ' : ξ < 1) :
    (∑ i, (Real.sqrt (p i):ℂ) * stripPower (p i) (-(ξ:ℂ))) =
      ((∑ i, p i ^ (1-ξ/2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_neg, stripPower_real (hp i) (by linarith), ← Complex.ofReal_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_of_add_eq (hp i) (show 1-ξ/2 ≠ 0 by linarith)
      (show 1/2 + (1 + -ξ)/2 = 1-ξ/2 by ring)]

end Delayed.Proof

end
end

section

/- Delayed.Proof.StripOrder -/
/-!
# A uniform Rényi order for the unit strip

The choice of order depends only on the fixed prime. The cost estimate
includes the conversion from natural logarithms to bits.
-/

open scoped NNReal

namespace Delayed.Proof

theorem mask_kraus_size (p a b q : ℕ) (hp : 40000 ≤ p) (hs : a*p + b*q ≤ p^3) :
    a*p + b*q*p ≤ p^4 := by
  calc
    _ ≤ a*p*p + b*q*p := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (show 0 < p by omega)) _
    _ = (a*p + b*q)*p := (add_mul _ _ _).symm
    _ ≤ p^3*p := Nat.mul_le_mul_right p hs
    _ = _ := (pow_succ _ _).symm

theorem strip_order (p : ℕ) (hp : 40000 ≤ p) :
    ∃ (ξ : ℝ) (β : ℝ≥0), ξ = 1 / (16 * (p:ℝ)^5) ∧ (β:ℝ) = 1 / (1-ξ) ∧
      0 < ξ ∧ ξ < 1 ∧ 1 < β ∧ β ≤ 2 ∧
      2 * ξ * (1 + 2*(p:ℝ)^4) / Real.log 2 ≤ 1 / (2*(p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hp5 : 2*(p:ℝ) ≤ (p:ℝ)^5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (2:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hp2 4)) hp0.le
  let ξ := 1 / (16 * (p:ℝ)^5)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hhalf : ξ ≤ 1/2 := by
    unfold ξ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu : ξ < 1 := by linarith
  have hd := sub_pos.mpr hu
  let β : ℝ≥0 := ⟨1 / (1-ξ), (by positivity)⟩
  refine ⟨ξ, β, rfl, rfl, hξ, hu, ?_, ?_, ?_⟩
  · change (1:ℝ) < 1 / (1-ξ)
    rw [lt_div_iff₀ hd]
    linarith
  · change 1 / (1-ξ) ≤ (2:ℝ)
    rw [div_le_iff₀ hd]
    linarith
  · have hlog : 5/8 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hl : 0 < Real.log 2 := by linarith
    calc
      _ = (1 + 2*(p:ℝ)^4) / (8*(p:ℝ)^5*Real.log 2) := by
        unfold ξ
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hp5, mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (p:ℝ)^5)]

end Delayed.Proof

end

section

/- Delayed.Proof.TestOrder -/
/-!
# The common integer root in the output tests

Converting the strip parameter to an integer root keeps every entropy
comparison polynomial after clearing the powers of two.
-/

set_option autoImplicit false
open scoped NNReal
namespace Delayed.Proof

theorem test_order (p : ℕ) (hp : 40000 ≤ p) :
    ∃ (s : ℕ) (ξ : ℝ), 0 < s ∧ 0 < ξ ∧ ξ < 1 ∧
      let β := 1 + (s:ℝ≥0)⁻¹
      1 < β ∧ β ≤ 2 ∧ (β:ℝ) = 1 / (1-ξ) ∧
      2 * ξ * (1 + 2*(p:ℝ)^4) / Real.log 2 ≤ 1 / (2*(p:ℝ)) := by
  obtain ⟨ξ, β, he, hb, hξ, hξ', lo, hi, hc⟩ := strip_order p hp
  let s := 16*p^5-1
  have hp5 : 0 < p^5 := pow_pos (show 0 < p by omega) _
  have hs : 0 < s := by unfold s; omega
  have ht : 16*p^5 = s+1 := by unfold s; omega
  have h : 16*(p:ℝ)^5 = (s:ℝ)+1 := by exact_mod_cast ht
  have eq : 1 + (s:ℝ≥0)⁻¹ = β := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast, hb, he, h]
    have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
    rw [eq_div_iff (by rw [he, h] at hξ'; exact (sub_pos.mpr hξ').ne')]
    field_simp
    ring
  refine ⟨s, ξ, hs, hξ, hξ', ?_⟩
  dsimp only
  rw [eq]
  exact ⟨lo, hi, hb, hc⟩

end Delayed.Proof

end


