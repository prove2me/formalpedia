-- Prove2me | Definitions.hex_f3.hex_79.Def_NCTBatch054
-- name    : NCTBatch054
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:13:45.724954+00:00
-- url     : https://prove2.me/theorems/f37901f0-6b45-5cb0-8372-451f40072c3e
-- title:
--   Arithmetization of Boolean circuits
-- statement:
--   Variables for the inputs and gates of a Boolean circuit obey consistency equations of bounded degree. The resulting system represents the circuit evaluation. Finite queries read the corresponding bits from the assignment.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CL/DetypingProgQueries.lean
--   Companion modules in the same revision include MIPRE.Foundations.PVM, MIPRE.Foundations.SAT.CircuitArithmetization, MIPRE.Foundations.CL.DetypingQueries, MIPRE.Foundations.SAT.FiniteCircuitArithmetization, MIPRE.Foundations.Introspection.Measurements.

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.CharP.Two
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_5e.hex_39.Def_NCTBatch039
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.PVM -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Observables of a projective measurement

A projective measurement `P : Λ → Matrix n n ℂ` and a weighting `ε : Λ → ℂ` give the operator
`pvmObs P ε = ∑_a ε a • P a`. The one fact worth isolating is that this is a **ring
homomorphism** in `ε`:

`pvmObs P ε * pvmObs P δ = pvmObs P (ε * δ)`,  `pvmObs P 1 = 1`,

because the projections are mutually orthogonal (`IsPVM.orthogonal`). Everything the rigidity
arguments want about signed sums of a projective measurement follows: with `ε` valued in
`{±1}`, `pvmObs P ε` is a self-adjoint reflection; two weightings of the *same* measurement
commute, whatever they are; and if `ε δ η` is constantly `s` then `pvmObs P ε * pvmObs P δ *
pvmObs P η = s • 1` exactly.

That last one is what a linear-constraint-system game's Alice-side dilation buys: the three
reflections of one constraint commute and multiply to the constraint's sign, with no error
term. Blueprint `lem:ms-direct-anticomm` is the consumer.

The rules are those of a projective measurement in any `⋆`-algebra
(`MIPRE/Foundations/Measurement.lean`, `IsPVMIn`), of which a matrix projective measurement is one
(`IsPVM.toIn`): this file proves only what is about matrices, that the elements of a matrix
projective measurement are mutually orthogonal (`IsPVM.orthogonal`), and derives the rest.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped ComplexOrder MatrixOrder

variable {n Λ : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ]

/-- A **projective measurement** on `Matrix n n ℂ`: self-adjoint idempotents summing to one.
Stated as a predicate on a bare family rather than a bundled structure, because the families
this is applied to arrive from `exists_projective_dilation` in exactly this shape. -/
structure IsPVM (P : Λ → Matrix n n ℂ) : Prop where
  /-- Each element is self-adjoint. -/
  isSelfAdjoint : ∀ a, (P a)ᴴ = P a
  /-- Each element is idempotent. -/
  idem : ∀ a, P a * P a = P a
  /-- The elements sum to one. -/
  sum_eq_one : ∑ a, P a = 1

namespace IsPVM

variable {P : Λ → Matrix n n ℂ}

omit [DecidableEq Λ] in
theorem posSemidef (h : IsPVM P) (a : Λ) : (P a).PosSemidef := by
  have : P a = (P a)ᴴ * P a := by rw [h.isSelfAdjoint, h.idem]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq Λ] in
theorem nonneg (h : IsPVM P) (a : Λ) : (0 : Matrix n n ℂ) ≤ P a :=
  Matrix.nonneg_iff_posSemidef.mpr (h.posSemidef a)

/-- **The elements of a projective measurement are mutually orthogonal.** Conjugating
`∑_c P c = 1` by `P a` makes the off-diagonal compressions a family of positive matrices
summing to zero, so each is zero, and `P a P b P a = 0` forces `P b P a = 0`. -/
theorem orthogonal (h : IsPVM P) {a b : Λ} (hab : a ≠ b) : P a * P b = 0 := by
  classical
  -- the compressions `P a P c P a` for `c ≠ a` sum to zero
  have hsum : ∑ c ∈ univ.erase a, P a * P c * P a = 0 := by
    have hall : ∑ c : Λ, P a * P c * P a = P a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq_one, Matrix.mul_one, h.idem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hall
    have hdiag : P a * P a * P a = P a := by rw [h.idem, h.idem]
    rw [hdiag] at hall
    have := hall
    linear_combination (norm := module) this
  -- each compression is positive
  have hpos : ∀ c : Λ, (0 : Matrix n n ℂ) ≤ P a * P c * P a := by
    intro c
    have hc : P a * P c * P a = (P a)ᴴ * P c * P a := by rw [h.isSelfAdjoint]
    rw [hc]
    exact Matrix.nonneg_iff_posSemidef.mpr ((h.posSemidef c).conjTranspose_mul_mul_same _)
  have hb : P a * P b * P a = 0 := by
    refine le_antisymm ?_ (hpos b)
    calc P a * P b * P a ≤ ∑ c ∈ univ.erase a, P a * P c * P a :=
          Finset.single_le_sum (fun c _ => hpos c) (Finset.mem_erase.mpr ⟨hab.symm, mem_univ b⟩)
      _ = 0 := hsum
  -- hence `P b P a = 0`, and its adjoint
  have hstar : (P b * P a)ᴴ * (P b * P a) = 0 := by
    rw [Matrix.conjTranspose_mul, h.isSelfAdjoint, h.isSelfAdjoint]
    calc P a * P b * (P b * P a) = P a * (P b * P b) * P a := by
          simp only [Matrix.mul_assoc]
      _ = P a * P b * P a := by rw [h.idem]
      _ = 0 := hb
  have hba : P b * P a = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hstar
  have := congrArg Matrix.conjTranspose hba
  rwa [Matrix.conjTranspose_mul, h.isSelfAdjoint, h.isSelfAdjoint,
    Matrix.conjTranspose_zero] at this

/-- **A matrix projective measurement is a projective measurement in the matrix algebra**
(`MIPRE/Foundations/Measurement.lean`), orthogonality included. -/
theorem toIn (h : IsPVM P) : IsPVMIn P :=
  ⟨h.isSelfAdjoint, h.idem, h.sum_eq_one, h.orthogonal⟩

omit [DecidableEq Λ] in
/-- Conversely, a projective measurement in the matrix algebra is a matrix projective
measurement. -/
theorem _root_.MIPRE.IsPVMIn.toIsPVM {P : Λ → Matrix n n ℂ} (h : IsPVMIn P) : IsPVM P :=
  ⟨h.star_eq, h.idem, h.sum_eq_one⟩

/-- **Coarse-graining a projective measurement gives a projective measurement.** Summing the
elements over a level set of `f` preserves self-adjointness, and mutual orthogonality
(`IsPVM.orthogonal`) makes the sum idempotent; the level sets partition the outcomes, so the sums
still add to one. This is what makes the expansion stage's convolutions projective. -/
theorem coarse {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (h : IsPVM P) (f : Λ → Λ') :
    IsPVM (fun c => ∑ a ∈ univ.filter fun a => f a = c, P a) :=
  (h.toIn.coarse f).toIsPVM

/-- `P a * P b` is `P a` on the diagonal and zero off it. -/
theorem mul_eq_ite (h : IsPVM P) (a b : Λ) :
    P a * P b = if a = b then P a else 0 :=
  h.toIn.mul_eq_ite a b

end IsPVM

/-! ## The observable of a weighting

`pvmObs P ε = ∑_a ε a • P a` is defined for any measurement in any `ℂ`-module
(`MIPRE/Foundations/Measurement.lean`); these are its rules for a matrix projective measurement,
the instances of `IsPVMIn.pvmObs_mul` and its companions. -/

variable {P : Λ → Matrix n n ℂ}

end MIPRE

end

end

/- MIPRE.Foundations.SAT.CircuitArithmetization -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Bounded-degree circuit consistency polynomials

In characteristic two, `1 + w + rhs` is the indicator of Boolean gate
consistency. Input-copy routing bounds the uses of external variables as well
as gate variables. The output literal is included explicitly.
-/

noncomputable section

namespace MIPRE.SAT.Circuit

open MvPolynomial LowDegree Finset

variable {F : Type*} [Field F]

/-- A gate's right-hand-side polynomial, with routed input copies. -/
def gateArith (C : Circuit) (k : ℕ) : Gate → MvPolynomial (ℕ ⊕ ℕ) F
  | .input i => X (C.inputRef k i)
  | .const b => MvPolynomial.C (ofBool b)
  | .and u v => X (.inr u) * X (.inr v)
  | .or u v => 1 - (1 - X (.inr u)) * (1 - X (.inr v))
  | .not u => 1 - X (.inr u)

/-- The consistency factor for gate `k`. -/
def consistencyFactor (C : Circuit) (k : ℕ) : MvPolynomial (ℕ ⊕ ℕ) F :=
  1 + X (.inr k) + C.gateArith k (C.gates.getD k (.const false))

/-- All gate-consistency factors, together with the output literal. -/
def routedArith (C : Circuit) : MvPolynomial (ℕ ⊕ ℕ) F :=
  (∏ k ∈ range C.size, C.consistencyFactor k) * X (.inr (C.size - 1))

/-- Contribution from an external-input copy link. -/
def inputWeight (C : Circuit) (k : ℕ) (v : ℕ ⊕ ℕ) : ℕ :=
  match C.gates.getD k (.const false) with
  | .input i => if v = C.inputRef k i then 1 else 0
  | _ => 0

/-- Contribution from ordinary gate references, counting repeated references. -/
def refWeight (g : Gate) : ℕ ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr j => g.refs.count j

theorem count_pair (u w j : ℕ) :
    [u, w].count j = (if j = u then 1 else 0) + (if j = w then 1 else 0) := by
  by_cases hu : u = j <;> by_cases hw : w = j <;> simp [hu, hw, eq_comm]

theorem degree_one_sub (p : MvPolynomial (ℕ ⊕ ℕ) F) (v : ℕ ⊕ ℕ) :
    (1 - p).degreeOf v ≤ p.degreeOf v := by simpa using degreeOf_sub_le v 1 p

theorem degreeOf_gateArith (C : Circuit) (k : ℕ) (v : ℕ ⊕ ℕ) :
    (C.gateArith (F := F) k (C.gates.getD k (.const false))).degreeOf v ≤
      C.inputWeight k v + refWeight (C.gates.getD k (.const false)) v := by
  unfold inputWeight
  generalize C.gates.getD k (.const false) = g
  cases g with
  | input i => cases v <;> simp [gateArith, refWeight, Gate.refs, degreeOf_X]
  | const b => cases v <;> simp [gateArith, refWeight, Gate.refs]
  | and u w =>
    have h := degreeOf_mul_le v (X (.inr u) : MvPolynomial (ℕ ⊕ ℕ) F) (X (.inr w))
    cases v <;> simpa [gateArith, refWeight, Gate.refs, count_pair, degreeOf_X] using h
  | or u w =>
    have ha := degree_one_sub (F := F) ((1 - X (.inr u)) * (1 - X (.inr w))) v
    have hb := degreeOf_mul_le v (1 - X (.inr u) : MvPolynomial (ℕ ⊕ ℕ) F) (1 - X (.inr w))
    have hc := Nat.add_le_add (degree_one_sub (F := F) (X (.inr u)) v)
      (degree_one_sub (F := F) (X (.inr w)) v)
    have h := ha.trans (hb.trans hc)
    cases v <;> simpa [gateArith, refWeight, Gate.refs, count_pair, degreeOf_X] using h
  | not u =>
    have h := degree_one_sub (X (.inr u) : MvPolynomial (ℕ ⊕ ℕ) F) v
    cases v with
    | inl i => simpa [gateArith, refWeight, Gate.refs, degreeOf_X] using h
    | inr j =>
      by_cases hu : u = j <;> simpa [gateArith, refWeight, Gate.refs, degreeOf_X, hu, eq_comm] using h

theorem degreeOf_consistencyFactor (C : Circuit) (k : ℕ) (v : ℕ ⊕ ℕ) :
    (C.consistencyFactor (F := F) k).degreeOf v ≤
      (if v = .inr k then 1 else 0) + C.inputWeight k v +
        refWeight (C.gates.getD k (.const false)) v := by
  have h := degreeOf_gateArith (F := F) C k v
  have h' := degreeOf_add_le v (1 + X (.inr k))
    (C.gateArith (F := F) k (C.gates.getD k (.const false)))
  have h₀ := degreeOf_add_le v (1 : MvPolynomial (ℕ ⊕ ℕ) F) (X (.inr k))
  simp only [degreeOf_one, degreeOf_X, zero_le, max_eq_right] at h₀
  change _ ≤ _ at h'
  unfold consistencyFactor
  exact h'.trans (max_le (by omega) (by omega))

/-- Copy routing contributes at most one occurrence of any variable. -/
theorem sum_inputWeight_le (C : Circuit) (v : ℕ ⊕ ℕ) :
    ∑ k ∈ range C.size, C.inputWeight k v ≤ 1 := by
  rw [Finset.sum_le_one_iff]
  intro a b ha hb hwa hwb
  have key (k : ℕ) (hk : C.inputWeight k v ≠ 0) :
      ∃ i, C.gates.getD k (.const false) = .input i ∧ v = C.inputRef k i := by
    unfold inputWeight at hk
    split at hk <;> try contradiction
    split_ifs at hk with h
    · exact ⟨_, ‹_ = Gate.input _›, h⟩
    · contradiction
  obtain ⟨i, hi, hv⟩ := key a hwa
  obtain ⟨j, hj, hv'⟩ := key b hwb
  refine ⟨inputRef_injective C hi hj (hv.symm.trans hv'), ?_⟩
  simp only [inputWeight, hi, if_pos hv]

theorem sum_getD (l : List Gate) (f : Gate → ℕ) :
    ∑ k ∈ range l.length, f (l.getD k (.const false)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, List.map_cons, List.sum_cons]
    omega

theorem sum_refWeight (C : Circuit) (v : ℕ ⊕ ℕ) :
    ∑ k ∈ range C.size, refWeight (C.gates.getD k (.const false)) v =
      match v with | .inl _ => 0 | .inr j => C.fanout j := by
  rw [show C.size = C.gates.length from rfl, sum_getD C.gates (fun g => refWeight g v)]
  cases v with
  | inl i => simp [refWeight]
  | inr j => rfl

/-- A degree-five bound for the characteristic-two construction, stronger than
the degree-six bound required by the PCP interface. -/
theorem degreeOf_routedArith_le (C : Circuit) (hC : C.WellFormed) (v : ℕ ⊕ ℕ) :
    (C.routedArith (F := F)).degreeOf v ≤ 5 := by
  have hf := degreeOf_mul_le v
    (∏ k ∈ range C.size, C.consistencyFactor (F := F) k) (X (.inr (C.size - 1)))
  have hp := (degreeOf_prod_le v (range C.size) (fun k => C.consistencyFactor (F := F) k)).trans
    (Finset.sum_le_sum (fun k _ => degreeOf_consistencyFactor (F := F) C k v))
  simp only [Finset.sum_add_distrib] at hp
  have hi := sum_inputWeight_le C v
  have hr : (∑ k ∈ range C.size, refWeight (C.gates.getD k (.const false)) v) ≤ 2 := by
    rw [sum_refWeight]
    cases v with
    | inl i => exact Nat.zero_le 2
    | inr j => exact hC.fanout_le j
  have hs : (∑ k ∈ range C.size, if v = Sum.inr k then 1 else 0) ≤ 1 := by
    cases v with
    | inl i => simp
    | inr j => simp only [Sum.inr.injEq, sum_ite_eq, mem_range]; split <;> omega
  have ho : (X (.inr (C.size - 1)) : MvPolynomial (ℕ ⊕ ℕ) F).degreeOf v ≤ 1 := by
    rw [degreeOf_X]
    split <;> omega
  change _ ≤ _ at hf
  unfold routedArith
  omega

/-- Boolean evaluation of a gate's polynomial. -/
theorem eval_gateArith (C : Circuit) (k : ℕ) (g : Gate) (x w : ℕ → Bool)
    (href : ∀ u ∈ g.refs, u < k) :
    MvPolynomial.eval (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
      (C.gateArith k g) = ofBool (g.eval
        (fun i => Sum.elim x w (C.inputRef k i)) (List.ofFn fun j : Fin k => w j)) := by
  have hv (u : ℕ) (hu : u < k) : (List.ofFn fun j : Fin k => w j).getD u false = w u := by
    simp [List.getD_eq_getElem?_getD, hu]
  cases g with
  | input i =>
    simp only [gateArith, eval_X, Gate.eval]
    cases C.inputRef k i <;> rfl
  | const b => simp [gateArith, Gate.eval]
  | and u v =>
    have hu := hv u (href u (by simp [Gate.refs]))
    have hv' := hv v (href v (by simp [Gate.refs]))
    simp only [gateArith, map_mul, eval_X, Sum.elim_inr, Gate.eval, hu, hv']
    cases w u <;> cases w v <;> simp [ofBool]
  | or u v =>
    have hu := hv u (href u (by simp [Gate.refs]))
    have hv' := hv v (href v (by simp [Gate.refs]))
    simp only [gateArith, map_sub, map_one, map_mul, eval_X, Sum.elim_inr, Gate.eval, hu, hv']
    cases w u <;> cases w v <;> simp [ofBool]
  | not u =>
    have hu := hv u (href u (by simp [Gate.refs]))
    simp only [gateArith, map_sub, map_one, eval_X, Sum.elim_inr, Gate.eval, hu]
    cases w u <;> simp [ofBool]

variable [CharP F 2]

/-- In characteristic two, the factor is exactly the Boolean consistency indicator. -/
theorem eval_consistencyFactor (C : Circuit) (hC : C.WellFormed) (k : ℕ) (hk : k < C.size)
    (x w : ℕ → Bool) :
    MvPolynomial.eval (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
      (C.consistencyFactor k) =
        if w k = (C.gates.getD k (.const false)).eval
          (fun i => Sum.elim x w (C.inputRef k i)) (List.ofFn fun j : Fin k => w j)
        then 1 else 0 := by
  have href : ∀ u ∈ (C.gates.getD k (.const false)).refs, u < k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hC.refs_lt k hk
  rw [consistencyFactor, map_add, map_add, map_one, eval_X, eval_gateArith C k _ x w href]
  change 1 + ofBool (w k) + ofBool _ = _
  generalize (C.gates.getD k (.const false)).eval
    (fun i => Sum.elim x w (C.inputRef k i)) (List.ofFn fun j : Fin k => w j) = b
  cases w k <;> cases b <;> simp [ofBool, CharTwo.add_self_eq_zero]

/-- The polynomial is one precisely on consistent accepting Boolean assignments. -/
theorem eval_routedArith_iff (C : Circuit) (hC : C.WellFormed) (x w : ℕ → Bool) :
    MvPolynomial.eval (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
      C.routedArith = 1 ↔ C.RoutedConsistent x w ∧ w (C.size - 1) = true := by
  rw [routedArith, map_mul, map_prod, eval_X]
  by_cases hc : C.RoutedConsistent x w
  · have hp : (∏ k ∈ range C.size, MvPolynomial.eval
        (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
        (C.consistencyFactor k)) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      rw [eval_consistencyFactor C hC k (mem_range.mp hk) x w, if_pos (hc k (mem_range.mp hk))]
    rw [hp]
    simp only [one_mul, hc, true_and, Sum.elim_inr]
    cases w (C.size - 1) <;> simp [ofBool]
  · have hn : ∃ k, k < C.size ∧ w k ≠ (C.gates.getD k (.const false)).eval
        (fun i => Sum.elim x w (C.inputRef k i)) (List.ofFn fun j : Fin k => w j) := by
      simpa only [RoutedConsistent, not_forall, exists_prop] using hc
    obtain ⟨k, hk, he⟩ := hn
    have hp : (∏ k ∈ range C.size, MvPolynomial.eval
        (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
        (C.consistencyFactor k)) = 0 := by
      apply Finset.prod_eq_zero (mem_range.mpr hk)
      rw [eval_consistencyFactor C hC k hk x w, if_neg he]
    simp [hp, hc]

omit [CharP F 2] in
theorem prod_zero_or_one {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i = 0 ∨ f i = 1) : (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a (mem_insert_self _ _) with h₀ | h₁
    · simp [h₀]
    · rw [h₁, one_mul]
      exact ih (fun i hi => h i (mem_insert_of_mem hi))

/-- Every Boolean assignment gives a Boolean field value, including rejected ones. -/
theorem eval_routedArith_bool (C : Circuit) (hC : C.WellFormed) (x w : ℕ → Bool) :
    MvPolynomial.eval (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
      C.routedArith = 0 ∨
    MvPolynomial.eval (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j)))
      C.routedArith = 1 := by
  rw [routedArith, map_mul, map_prod, eval_X]
  have hp := prod_zero_or_one (range C.size) (fun k => MvPolynomial.eval
    (Sum.elim (fun i => (ofBool (x i) : F)) (fun j => ofBool (w j))) (C.consistencyFactor k))
    (by
      intro k hk
      rw [eval_consistencyFactor C hC k (mem_range.mp hk) x w]
      split <;> simp)
  rcases hp with hp | hp
  · simp [hp]
  · simp only [hp, one_mul, Sum.elim_inr]
    cases w (C.size - 1) <;> simp [ofBool]

end MIPRE.SAT.Circuit

end

end

/- MIPRE.Foundations.CL.DetypingQueries -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Query routing for the detyped CL presentation

The semantic specification of all branches of `types.tex`, `def:detyped-sampler`.
The level indices of factor and linear queries are zero based, as in `CLFun`.
These are equalities of the actual presentations' queries, not extra assumptions
on a future sampler program.
-/

noncomputable section

namespace MIPRE.CL

open Finset Classical

namespace CLFun

variable {F ι : Type*} [Semiring F] [DecidableEq ι] {k ℓ : ℕ}

/-- Truncation after concatenation keeps the full first part and truncates the second. -/
theorem truncate_concat_add (L : CLFun F ι k) (R : (ι → F) → CLFun F ι ℓ) (j : ℕ) :
    (L.concat R).truncate (j + k) = L.concat (fun u => (R u).truncate j) := by
  induction L generalizing R with
  | zero => simp [concat]
  | cons S L next ih =>
    simp only [concat_cons, Nat.add_succ, truncate_succ_cons]
    congr 1
    funext x
    exact ih x _

/-- Truncation inside the first part never visits a concatenation's continuation. -/
theorem truncate_concat_le (L : CLFun F ι k) (R : (ι → F) → CLFun F ι ℓ)
    (j : ℕ) (hj : j ≤ k) : (L.concat R).truncate j = L.truncate j := by
  induction L generalizing R j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | cons S L next ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [concat_cons, truncate_succ_cons]
      congr 1
      funext x
      exact ih x _ j (by omega)

end CLFun

namespace Detyping

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem content_proj_graph_compl (S : Finset (Graph.Coord T))
    (x : Coord T ι → ZMod 2) :
    pull .inr (proj (S.map Function.Embedding.inl)ᶜ x) = pull .inr x := by
  funext i
  simp [pull]

theorem graph_prefix (S : Finset (Graph.Coord T)) (x : Coord T ι → ZMod 2) :
    pull .inl (proj (S.map Function.Embedding.inl) x +
      proj (Sᶜ.map Function.Embedding.inl) (proj (S.map Function.Embedding.inl)ᶜ x)) =
      pull .inl x := by
  rw [pull_add, pull_proj, pull_proj, pull_proj_compl, proj_proj_self, proj_add_proj_compl]

/-- Expanding the first two levels exposes the exact prefix used for type selection. -/
theorem presentation_cons {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) :
    presentation E w P =
      .cons ((Graph.own w).map Function.Embedding.inl) ((RegLinear.id (Graph.own w)).embed .inl)
        (fun a => .cons ((Graph.own w)ᶜ.map Function.Embedding.inl)
          ((Graph.second E w (pull .inl a)).embed .inl)
          (fun b => (selected P (select E w (pull .inl (a + b)))).embed .inr)) := by
  simp [presentation, Graph.presentation, CLFun.embed, CLFun.concat]

/-- Marginals through level two are precisely graph marginals with zero content. -/
theorem marginal_graph {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (j : ℕ) (hj : j ≤ 2) (x : Coord T ι → ZMod 2) :
    ((presentation E w P).truncate j).eval x =
      push .inl (((Graph.presentation E w).truncate j).eval (pull .inl x)) := by
  rw [presentation, CLFun.truncate_concat_le _ _ j hj, CLFun.eval_truncate_embed]

/-- Later marginals pair the full graph question with the selected content marginal. -/
theorem marginal_content {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (j : ℕ) (x : Coord T ι → ZMod 2) :
    ((presentation E w P).truncate (j + 2)).eval x = Sum.elim
      ((Graph.presentation E w).eval (pull .inl x))
      (((selected P (select E w (pull .inl x))).truncate j).eval (pull .inr x)) := by
  have hs : ∀ u, (selected P u).ExactlyOn univ := by
    intro u
    cases u with
    | none => exact CLFun.zeroOn_exactlyOn _ _ (fun h => False.elim (by omega))
    | some t => exact hP t
  rw [presentation, CLFun.truncate_concat_add, CLFun.SupportedOn.eval_concat
    ((Graph.presentation_exactlyOn E w).embed .inl).supportedOn
    (fun x => (((hs _).embed .inr).supportedOn.truncate j)) disjoint_registers]
  simp only [CLFun.eval_embed, pull_push, select_output, CLFun.eval_truncate_embed]
  funext q
  cases q <;> simp

/-- The first factor is the player's own two graph blocks. -/
theorem factor_first {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (x : Coord T ι → ZMod 2) :
    (presentation E w P).factorOfPrefix 0 x = (Graph.own w).map Function.Embedding.inl := rfl

/-- The second factor is the entire opposite pair of graph blocks. -/
theorem factor_second {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (x : Coord T ι → ZMod 2) :
    (presentation E w P).factorOfPrefix 1 x = (Graph.own w)ᶜ.map Function.Embedding.inl := rfl

/-- Later factors are exactly the selected content factors, read from the content prefix. -/
theorem factor_content {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (j : ℕ) (x : Coord T ι → ZMod 2) :
    (presentation E w P).factorOfPrefix (j + 2) x =
      ((selected P (select E w (pull .inl x))).factorOfPrefix j (pull .inr x)).map
        Function.Embedding.inr := by
  rw [presentation_cons]
  simp only [Nat.add_succ, Nat.add_zero, CLFun.factorOfPrefix_cons_succ,
    CLFun.factorOfPrefix_embed, graph_prefix, content_proj_graph_compl]

/-- The first linear query copies the player's own graph blocks. -/
theorem linear_first {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (x y : Coord T ι → ZMod 2) :
    (presentation E w P).mapOfPrefix 0 x y = push .inl (proj (Graph.own w) (pull .inl y)) := rfl

/-- The second linear query keeps the neighbor bit selected by the graph prefix. -/
theorem linear_second {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (x y : Coord T ι → ZMod 2) :
    (presentation E w P).mapOfPrefix 1 x y =
      push .inl (Graph.second E w (proj (Graph.own w) (pull .inl x)) (pull .inl y)) := by
  rw [presentation_cons]
  simp only [CLFun.mapOfPrefix_cons_succ, CLFun.mapOfPrefix_cons_zero,
    RegLinear.toLinearMap_apply, RegLinear.embed_apply, pull_proj]

/-- Later linear queries are exactly the selected typed queries, with zero graph output. -/
theorem linear_content {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (j : ℕ) (x y : Coord T ι → ZMod 2) :
    (presentation E w P).mapOfPrefix (j + 2) x y =
      push .inr ((selected P (select E w (pull .inl x))).mapOfPrefix j
        (pull .inr x) (pull .inr y)) := by
  rw [presentation_cons]
  simp only [Nat.add_succ, Nat.add_zero, CLFun.mapOfPrefix_cons_succ,
    CLFun.mapOfPrefix_embed, graph_prefix, content_proj_graph_compl]

end Detyping
end MIPRE.CL

end
end

/- MIPRE.Foundations.SAT.FiniteCircuitArithmetization -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Circuit arithmetization on exactly the input and gate variables

The first `C.inputs` coordinates are the inputs, followed by the `C.size` gate
variables. No new variables are needed for routing repeated input reads.
-/

noncomputable section

namespace MIPRE.SAT.Circuit

open MvPolynomial LowDegree

variable {F : Type*} [Field F]

/-- Embed the exact finite coordinate set into input and gate indices. -/
def wireEmbedding (C : Circuit) : Fin (C.inputs + C.size) → ℕ ⊕ ℕ :=
  Sum.map Fin.val Fin.val ∘ finSumFinEquiv.symm

theorem wireEmbedding_injective (C : Circuit) : Function.Injective C.wireEmbedding :=
  (Fin.val_injective.sumMap Fin.val_injective).comp finSumFinEquiv.symm.injective

@[simp] theorem wireEmbedding_input (C : Circuit) (i : Fin C.inputs) :
    C.wireEmbedding (Fin.castAdd C.size i) = .inl i.val := by simp [wireEmbedding]

@[simp] theorem wireEmbedding_gate (C : Circuit) (j : Fin C.size) :
    C.wireEmbedding (Fin.natAdd C.inputs j) = .inr j.val := by simp [wireEmbedding]

/-- The routed polynomial restricted to the exact finite coordinate set. -/
def finiteArith (C : Circuit) : MvPolynomial (Fin (C.inputs + C.size)) F :=
  killCompl C.wireEmbedding_injective C.routedArith

theorem degreeOf_finiteArith_le (C : Circuit) (hC : C.WellFormed)
    (i : Fin (C.inputs + C.size)) : (C.finiteArith (F := F)).degreeOf i ≤ 5 :=
  (degreeOf_killCompl_le C.wireEmbedding_injective C.routedArith i).trans
    (degreeOf_routedArith_le C hC _)

/-- Read the finite assignment's input part, with false outside the circuit. -/
def inputPart (C : Circuit) (z : Fin (C.inputs + C.size) → Bool) (i : ℕ) : Bool :=
  if h : i < C.inputs then z (Fin.castAdd C.size ⟨i, h⟩) else false

/-- Read the finite assignment's gate part, with false outside the circuit. -/
def gatePart (C : Circuit) (z : Fin (C.inputs + C.size) → Bool) (j : ℕ) : Bool :=
  if h : j < C.size then z (Fin.natAdd C.inputs ⟨j, h⟩) else false

theorem eval_finiteArith (C : Circuit) (z : Fin (C.inputs + C.size) → Bool) :
    MvPolynomial.eval (fun i => (ofBool (z i) : F)) C.finiteArith =
      MvPolynomial.eval (Sum.elim (fun i => ofBool (C.inputPart z i))
        (fun j => ofBool (C.gatePart z j))) C.routedArith := by
  apply eval_killCompl_eq
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [inputPart]
      rfl
    · simp [gatePart]
      rfl
  · intro v hv
    cases v with
    | inl i =>
      have hi : ¬ i < C.inputs := by
        intro hi
        exact hv ⟨Fin.castAdd C.size ⟨i, hi⟩, wireEmbedding_input C ⟨i, hi⟩⟩
      simp [inputPart, hi, ofBool]
    | inr j =>
      have hj : ¬ j < C.size := by
        intro hj
        exact hv ⟨Fin.natAdd C.inputs ⟨j, hj⟩, wireEmbedding_gate C ⟨j, hj⟩⟩
      simp [gatePart, hj, ofBool]

variable [CharP F 2]

/-- The finite polynomial enforces all gate values and the output literal. -/
theorem eval_finiteArith_iff (C : Circuit) (hC : C.WellFormed)
    (z : Fin (C.inputs + C.size) → Bool) :
    MvPolynomial.eval (fun i => (ofBool (z i) : F)) C.finiteArith = 1 ↔
      C.RoutedConsistent (C.inputPart z) (C.gatePart z) ∧ C.gatePart z (C.size - 1) = true := by
  rw [eval_finiteArith, eval_routedArith_iff C hC]

/-- Boolean-valuedness is retained on the exact finite coordinate set. -/
theorem eval_finiteArith_bool (C : Circuit) (hC : C.WellFormed)
    (z : Fin (C.inputs + C.size) → Bool) :
    MvPolynomial.eval (fun i => (ofBool (z i) : F)) C.finiteArith = 0 ∨
    MvPolynomial.eval (fun i => (ofBool (z i) : F)) C.finiteArith = 1 := by
  rw [eval_finiteArith]
  exact eval_routedArith_bool C hC _ _

/-- A finite assignment whose input coordinates equal `x` reads `x` on every
input the circuit can use. -/
theorem inputPart_eq (C : Circuit) (x : ℕ → Bool) (z : Fin (C.inputs + C.size) → Bool)
    (h : ∀ i : Fin C.inputs, z (Fin.castAdd C.size i) = x i) :
    ∀ i < C.inputs, C.inputPart z i = x i := by
  intro i hi
  simp only [inputPart, dif_pos hi]
  exact h ⟨i, hi⟩

/-- Exact-variable arithmetization of the accepting circuit relation. -/
theorem eval_iff_exists_finiteArith (C : Circuit) (hC : C.WellFormed) (x : ℕ → Bool) :
    C.eval x = true ↔ ∃ z : Fin (C.inputs + C.size) → Bool,
      (∀ i : Fin C.inputs, z (Fin.castAdd C.size i) = x i) ∧
      MvPolynomial.eval (fun i => (ofBool (z i) : F)) C.finiteArith = 1 := by
  have hs : 0 < C.size := List.length_pos_iff.mpr hC.nonempty
  constructor
  · intro hx
    let z : Fin (C.inputs + C.size) → Bool :=
      Fin.addCases (fun i => x i) (fun j => C.valueAt x j)
    have hz : ∀ i : Fin C.inputs, z (Fin.castAdd C.size i) = x i := by intro i; simp [z]
    have hg : ∀ j < C.size, C.gatePart z j = C.valueAt x j := by
      intro j hj
      simp only [gatePart, dif_pos hj]
      simp only [z, Fin.addCases_right]
    have he := C.valueAt_congr hC.inputsLt (C.inputPart z) x (inputPart_eq C x z hz)
    refine ⟨z, hz, (eval_finiteArith_iff C hC z).mpr ⟨?_, ?_⟩⟩
    · apply (routedConsistent_iff C _ _).mpr
      intro k hk
      rw [hg k hk, he k]
    · rw [hg _ (by omega)]
      simpa [Circuit.eval, hC.nonempty, size] using hx
  · rintro ⟨z, hz, hp⟩
    have hc := (eval_finiteArith_iff C hC z).mp hp
    have hv := (eval_iff_routedConsistent C hC.nonempty (C.inputPart z)).mpr
      ⟨C.gatePart z, hc⟩
    rw [C.eval_congr hC.inputsLt (C.inputPart z) x (inputPart_eq C x z hz)] at hv
    exact hv

end MIPRE.SAT.Circuit

end

end

/- MIPRE.Foundations.Introspection.Measurements -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Projective sampling and joint hiding measurements -/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ}

theorem weyl_projectors_isPVM
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ) (hw : IsWeylFamily w) :
    IsPVM (proj w) where
  isSelfAdjoint a := proj_conjTranspose hw a
  idem a := by rw [proj_mul_proj hw, if_pos rfl]
  sum_eq_one := sum_proj hw

/-- Reading any linear map of a Weyl eigenbasis outcome is a projective measurement. -/
theorem linear_measurement_isPVM
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ) (hw : IsWeylFamily w)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) : IsPVM (synOf w L) :=
  (weyl_projectors_isPVM w hw).coarse L

/-- Jointly reading two commuting projective measurements gives a projective measurement. -/
theorem joint_measurement_isPVM {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : A → Matrix ι ι ℂ) (Q : B → Matrix ι ι ℂ) (hP : IsPVM P) (hQ : IsPVM Q)
    (hc : ∀ a b, Commute (P a) (Q b)) : IsPVM (fun ab : A × B => P ab.1 * Q ab.2) where
  isSelfAdjoint ab := by
    rw [Matrix.conjTranspose_mul, hP.isSelfAdjoint, hQ.isSelfAdjoint]
    exact (hc ab.1 ab.2).eq.symm
  idem ab := by
    rw [mul_assoc, ← mul_assoc (Q ab.2), (hc ab.1 ab.2).eq.symm,
      mul_assoc (P ab.1), hQ.idem, ← mul_assoc, hP.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one]
    exact hP.sum_eq_one

/-- The sampling and hiding readouts used by the honest introspection strategy form a PVM. -/
theorem sampling_hiding_isPVM
    (L R : (Fin n → F) →ₗ[F] (Fin n → F)) (hLR : CL.perp R.ker ≤ L.ker) :
    IsPVM (fun ab : (Fin n → F) × (Fin n → F) => synOf wZ L ab.1 * synOf wX R ab.2) :=
  joint_measurement_isPVM _ _ (linear_measurement_isPVM wZ isWeylFamily_wZ L)
    (linear_measurement_isPVM wX isWeylFamily_wX R) (linear_measurements_commute L R hLR)

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.CL.DetypingProgBits -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Contiguous graph and content encodings for detyping

The abstract sum of graph and content registers is numbered with the graph
first. Vector encodings are consequently ordinary concatenations of bit lists.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical
set_option linter.unusedSectionVars false

variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev graphDim (T : Type*) [Fintype T] := Fintype.card (Graph.Coord T)

def graphEquiv : Graph.Coord T ≃ Fin (graphDim T) := Fintype.equivFin _

def registerEquiv (s : ℕ) : Coord T (Fin s) ≃ Fin (graphDim T + s) :=
  (Equiv.sumCongr graphEquiv (Equiv.refl _)).trans finSumFinEquiv

def graphBits (g : Graph.Coord T → 𝔽₂) : Cost.BitStr :=
  toBits (push graphEquiv.toEmbedding g)

def graphOfBits (b : Cost.BitStr) : Graph.Coord T → 𝔽₂ :=
  pull graphEquiv.toEmbedding (ofBits (graphDim T) b)

@[simp] theorem graphOfBits_graphBits (g : Graph.Coord T → 𝔽₂) :
    graphOfBits (graphBits g) = g := by
  simp [graphBits, graphOfBits]

@[simp] theorem length_graphBits (g : Graph.Coord T → 𝔽₂) :
    (graphBits g).length = graphDim T := length_toBits _

theorem ofBits_take_eq (d : ℕ) (l : Cost.BitStr) : ofBits d (l.take d) = ofBits d l := by
  funext i
  simp [ofBits, List.getD_eq_getElem?_getD, i.isLt]

theorem graphOfBits_take_eq (l : Cost.BitStr) :
    graphOfBits (T := T) (l.take (graphDim T)) = graphOfBits l := by
  exact congrArg (pull graphEquiv.toEmbedding) (ofBits_take_eq (graphDim T) l)

theorem push_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    push (registerEquiv s).toEmbedding x =
      Fin.append (push graphEquiv.toEmbedding (pull .inl x)) (pull .inr x) := by
  funext i
  obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
  calc _ = x q := push_apply (registerEquiv s).toEmbedding x q
    _ = _ := by
      cases q with
      | inl q =>
        simp only [registerEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, Fin.append_left]
        exact (push_apply graphEquiv.toEmbedding (pull .inl x) q).symm
      | inr q => simp [registerEquiv, pull]

theorem toBits_append {m n : ℕ} (x : Fin m → 𝔽₂) (y : Fin n → 𝔽₂) :
    toBits (Fin.append x y) = toBits x ++ toBits y := by
  unfold toBits
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp
  · intro j; simp

/-- Numbering the sum registers is exactly concatenation of their bit strings. -/
theorem toBits_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    toBits (push (registerEquiv s).toEmbedding x) =
      graphBits (pull .inl x) ++ toBits (pull .inr x) := by
  rw [push_register, toBits_append]
  rfl

theorem bits_split (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    toBits z =
      graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)) ++
        toBits (pull .inr (pull (registerEquiv s).toEmbedding z)) := by
  rw [← toBits_register]
  congr 1
  funext i
  obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
  exact (push_apply (registerEquiv s).toEmbedding
    (pull (registerEquiv s).toEmbedding z) q).symm

/-- The graph parser reads exactly the graph part of every well-formed vector. -/
theorem graphOfBits_take (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    graphOfBits ((toBits z).take (graphDim T)) =
      pull .inl (pull (registerEquiv s).toEmbedding z) := by
  rw [bits_split s z]
  simp only [← length_graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)),
    List.take_left, graphOfBits_graphBits]

/-- The content parser reads exactly the independent content part. -/
theorem ofBits_drop (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    ofBits s ((toBits z).drop (graphDim T)) =
      pull .inr (pull (registerEquiv s).toEmbedding z) := by
  rw [bits_split s z]
  simp only [← length_graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)),
    List.drop_left, ofBits_toBits]

/-- The actual numbered detyped CL presentation used by the machine interface. -/
def numbered {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) : CLFun 𝔽₂ (Fin (graphDim T + s)) (ℓ + 2) :=
  (presentation E w.toBool P).embed (registerEquiv s).toEmbedding

theorem numbered_exactlyOn {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ) :
    (numbered E w P).ExactlyOn univ := by
  have h := (presentation_exactlyOn E w.toBool P hP hℓ).embed (registerEquiv s).toEmbedding
  simpa [numbered] using h

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingProgQueries -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Bit-list query formulas for the numbered detyping sampler

These identities connect the semantic CL construction to the executable
router's graph-prefix and content-suffix operations. Prefix validity for
forwarded content queries is derived from the original numbered prefix.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical

variable {T : Type*} [Fintype T] [DecidableEq T]

set_option linter.unusedSectionVars false

theorem toBits_zero (s : ℕ) : toBits (0 : Fin s → 𝔽₂) = List.replicate s false := by
  simp [toBits]

theorem graphBits_zero : graphBits (0 : Graph.Coord T → 𝔽₂) = List.replicate (graphDim T) false := by
  simp [graphBits, toBits_zero]

theorem graph_part_ofBits {s : ℕ} (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    pull .inl (pull (registerEquiv s).toEmbedding (ofBits (graphDim T + s) z)) =
      graphOfBits (z.take (graphDim T)) := by
  rw [← graphOfBits_take s, toBits_ofBits hz]

theorem content_part_ofBits {s : ℕ} (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    pull .inr (pull (registerEquiv s).toEmbedding (ofBits (graphDim T + s) z)) =
      ofBits s (z.drop (graphDim T)) := by
  rw [← ofBits_drop s, toBits_ofBits hz]

theorem toBits_register_graph (s : ℕ) (g : Graph.Coord T → 𝔽₂) :
    toBits (push (registerEquiv s).toEmbedding (push .inl g)) =
      graphBits g ++ List.replicate s false := by
  rw [toBits_register, pull_push]
  have h : pull (Function.Embedding.inr (α := Graph.Coord T)) (push .inl g) = (0 : Fin s → 𝔽₂) := by
    funext i; simp [pull]
  rw [h, toBits_zero]

theorem toBits_register_content (s : ℕ) (v : Fin s → 𝔽₂) :
    toBits (push (registerEquiv (T := T) s).toEmbedding (push .inr v)) =
      List.replicate (graphDim T) false ++ toBits v := by
  rw [toBits_register, pull_push]
  have h : pull (Function.Embedding.inl (β := Fin s)) (push .inr v) = (0 : Graph.Coord T → 𝔽₂) := by
    funext i; simp [pull]
  rw [h, graphBits_zero]

/-- Through the first two levels only graph bits are nonzero. -/
theorem numbered_marginal_graph {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (j : ℕ) (hj : j ≤ 2)
    (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    toBits (((numbered E w P).truncate j).eval (ofBits (graphDim T + s) z)) =
      graphBits (((Graph.presentation E w.toBool).truncate j).eval
        (graphOfBits (z.take (graphDim T)))) ++ List.replicate s false := by
  rw [numbered, CLFun.eval_truncate_embed, marginal_graph E w.toBool P j hj,
    toBits_register_graph, graph_part_ofBits z hz]

/-- Later marginals append the selected typed marginal to the complete graph view. -/
theorem numbered_marginal_content {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (r : ℕ) (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    toBits (((numbered E w P).truncate (r + 2)).eval (ofBits (graphDim T + s) z)) =
      graphBits ((Graph.presentation E w.toBool).eval (graphOfBits (z.take (graphDim T)))) ++
        toBits (((selected P (select E w.toBool (graphOfBits (z.take (graphDim T))))).truncate r).eval
          (ofBits s (z.drop (graphDim T)))) := by
  rw [numbered, CLFun.eval_truncate_embed, marginal_content E w.toBool P hP hℓ r,
    toBits_register]
  rw [graph_part_ofBits z hz, content_part_ofBits z hz]
  rfl

/-- Graph-level linear queries append a zero content block. -/
theorem numbered_linear_graph {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (k : ℕ) (hk : k < 2)
    (u y : Cost.BitStr) (hu : u.length = graphDim T + s) (hy : y.length = graphDim T + s) :
    toBits ((numbered E w P).mapOfPrefix k (ofBits (graphDim T + s) u) (ofBits (graphDim T + s) y)) =
      graphBits ((Graph.presentation E w.toBool).mapOfPrefix k
        (graphOfBits (u.take (graphDim T))) (graphOfBits (y.take (graphDim T)))) ++
        List.replicate s false := by
  have h : ∀ x z : Coord T (Fin s) → 𝔽₂,
      (presentation E w.toBool P).mapOfPrefix k x z =
        push .inl ((Graph.presentation E w.toBool).mapOfPrefix k (pull .inl x) (pull .inl z)) := by
    intro x z
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact linear_first E w.toBool P x z
    · exact linear_second E w.toBool P x z
  rw [numbered, CLFun.mapOfPrefix_embed, h, toBits_register_graph,
    graph_part_ofBits u hu, graph_part_ofBits y hy]

/-- Content-level linear queries prepend a zero graph block. -/
theorem numbered_linear_content {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (r : ℕ)
    (u y : Cost.BitStr) (hu : u.length = graphDim T + s) (hy : y.length = graphDim T + s) :
    toBits ((numbered E w P).mapOfPrefix (r + 2)
      (ofBits (graphDim T + s) u) (ofBits (graphDim T + s) y)) =
      List.replicate (graphDim T) false ++
        toBits ((selected P (select E w.toBool (graphOfBits (u.take (graphDim T))))).mapOfPrefix r
          (ofBits s (u.drop (graphDim T))) (ofBits s (y.drop (graphDim T)))) := by
  rw [numbered, CLFun.mapOfPrefix_embed, linear_content, toBits_register_content,
    graph_part_ofBits u hu, content_part_ofBits u hu, content_part_ofBits y hy]

def indicatorVec {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → 𝔽₂ :=
  fun i => if i ∈ S then 1 else 0

theorem toBits_indicator_equiv {ι : Type*} [DecidableEq ι] {s : ℕ}
    (e : ι ≃ Fin s) (S : Finset ι) :
    toBits (push e.toEmbedding (indicatorVec S)) = indicatorBits (S.map e.toEmbedding) := by
  unfold toBits indicatorBits
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have hp := push_apply e.toEmbedding (indicatorVec S) j
  change push e.toEmbedding (indicatorVec S) (e j) = _ at hp
  rw [hp]
  simp [indicatorVec]

theorem indicatorBits_register_graph {s : ℕ} (S : Finset (Graph.Coord T)) :
    indicatorBits ((S.map (Function.Embedding.inl (β := Fin s))).map (registerEquiv s).toEmbedding) =
      indicatorBits (S.map graphEquiv.toEmbedding) ++ List.replicate s false := by
  rw [← toBits_indicator_equiv (registerEquiv s)]
  have h : indicatorVec (S.map (Function.Embedding.inl (β := Fin s))) =
      push .inl (indicatorVec S) := by
    funext q; cases q <;> simp [indicatorVec]
  rw [h, toBits_register_graph]
  congr 1
  exact toBits_indicator_equiv graphEquiv S

theorem indicatorBits_register_content {s : ℕ} (S : Finset (Fin s)) :
    indicatorBits ((S.map (Function.Embedding.inr (α := Graph.Coord T))).map (registerEquiv s).toEmbedding) =
      List.replicate (graphDim T) false ++ indicatorBits S := by
  rw [← toBits_indicator_equiv (registerEquiv s)]
  have h : indicatorVec (S.map (Function.Embedding.inr (α := Graph.Coord T))) =
      push .inr (indicatorVec S) := by
    funext q; cases q <;> simp [indicatorVec]
  rw [h, toBits_register_content]
  congr 1
  unfold toBits indicatorBits
  congr 1
  funext i
  simp [indicatorVec]

/-- Graph factors append zero membership bits for the content register. -/
theorem numbered_factor_graph {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (k : ℕ) (hk : k < 2)
    (u : Cost.BitStr) (hu : u.length = graphDim T + s) :
    indicatorBits ((numbered E w P).factorOfPrefix k (ofBits (graphDim T + s) u)) =
      indicatorBits (((Graph.presentation E w.toBool).factorOfPrefix k
        (graphOfBits (u.take (graphDim T)))).map graphEquiv.toEmbedding) ++ List.replicate s false := by
  have h : ∀ x : Coord T (Fin s) → 𝔽₂,
      (presentation E w.toBool P).factorOfPrefix k x =
        ((Graph.presentation E w.toBool).factorOfPrefix k (pull .inl x)).map Function.Embedding.inl := by
    intro x
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  rw [numbered, CLFun.factorOfPrefix_embed, h, indicatorBits_register_graph, graph_part_ofBits u hu]

/-- Content factors prepend zero membership bits for the graph register. -/
theorem numbered_factor_content {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (r : ℕ)
    (u : Cost.BitStr) (hu : u.length = graphDim T + s) :
    indicatorBits ((numbered E w P).factorOfPrefix (r + 2) (ofBits (graphDim T + s) u)) =
      List.replicate (graphDim T) false ++
        indicatorBits ((selected P (select E w.toBool (graphOfBits (u.take (graphDim T))))).factorOfPrefix r
          (ofBits s (u.drop (graphDim T)))) := by
  rw [numbered, CLFun.factorOfPrefix_embed, factor_content, indicatorBits_register_content,
    graph_part_ofBits u hu, content_part_ofBits u hu]

theorem take_graph_append (g : Graph.Coord T → 𝔽₂) (v : Cost.BitStr) :
    (graphBits g ++ v).take (graphDim T) = graphBits g := by
  rw [← length_graphBits g, List.take_left]

theorem drop_graph_append (g : Graph.Coord T → 𝔽₂) (v : Cost.BitStr) :
    (graphBits g ++ v).drop (graphDim T) = v := by
  rw [← length_graphBits g, List.drop_left]

/-- A selected type receives a prefix that is valid for the original typed sampler. -/
theorem numbered_selected_prefix {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (u : Cost.BitStr)
    (hu : ∃ x, u = toBits (((numbered E w P).truncate (r + 1)).eval x))
    {t : T} (ht : select E w.toBool (graphOfBits (u.take (graphDim T))) = some t) :
    ∃ v, u.drop (graphDim T) = toBits (((P t).truncate (r - 1)).eval v) := by
  obtain ⟨x, rfl⟩ := hu
  have hi : r - 1 + 2 = r + 1 := by omega
  have hm := numbered_marginal_content E w P hP hℓ (r - 1) (toBits x) (length_toBits x)
  rw [ofBits_toBits, hi] at hm
  rw [hm] at ht ⊢
  simp only [take_graph_append, graphOfBits_graphBits, select_output] at ht
  refine ⟨ofBits s ((toBits x).drop (graphDim T)), ?_⟩
  rw [drop_graph_append, ht]
  rfl

end MIPRE.CL.Detyping

end
end


