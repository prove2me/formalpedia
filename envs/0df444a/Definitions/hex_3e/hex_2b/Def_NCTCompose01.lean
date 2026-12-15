-- Prove2me | Definitions.hex_3e.hex_2b.Def_NCTCompose01
-- name    : NCTCompose01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:37.846845+00:00
-- url     : https://prove2.me/theorems/3e2bd8e1-80f9-5638-a9f2-e65c2e2b8195
-- title:
--   Resource bounds and the three stages of tailored compression
-- statement:
--   Budgets bound sampling, answer lengths, and evaluation at a given input size. The three stage interfaces specify how question reduction, answer reduction, and parallel repetition transfer completeness, soundness, and these budgets.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Stages.lean
--   Companion modules in the same revision include MIPRE.Foundations.Pipeline.Budget, MIPRE.Foundations.Cost.Fold, MIPRE.Tailored.Verifier, MIPRE.Tailored.Compression, MIPRE.Foundations.Pipeline.Introspection.

import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.Pipeline.Budget -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Resource budgets of a verifier at one index

The four transformations of chapter 6 of the blueprint (introspection, oracularization,
answer reduction, parallel repetition) each take a normal form verifier and return one, and
each states its complexity as bounds on the output *in terms of bounds on the input*: the
paper's `TIME_𝒮(n)`, `TIME_𝒟(n)`, the dimension `s(n)` and the timeout bound `B_𝒟(n)` of a
decider in timeout-counter form. In the ambient cost model these are five numbers per index
(`MIPRE.Verifier` explains the degree): the running-time coefficients of the sampler and the
decider, their common degree in the size of the input, a bound on the dimension of the
questions, and a length of answers beyond which the decider rejects (`Verifier.RejectsLong`,
the ambient reading of "the decider first parses its answers against `B_𝒟(n)`"). `Budget`
collects them and `Verifier.Within V n R` says `V` respects `R` at index `n`.

Nothing here has content: it is the vocabulary in which the hypothesis structures of
`MIPRE.Foundations.Pipeline` state their complexity clauses, so that the composition
`MIPRE.GapCompression.ofPipeline` can chain them.
-/

namespace MIPRE

open Cost

/-- A resource budget at one index: a bound `S` on the sampler's running-time coefficient, `d`
on the dimension of its questions, `D` on the decider's running-time coefficient, `k` on the
degree of both running times in the size of the input, and `B` on the length of the answers
the decider can accept. -/
structure Budget where
  /-- Sampler running-time coefficient (`TIME_𝒮(n)`). -/
  S : ℕ
  /-- Dimension of the questions (`s(n)`). -/
  d : ℕ
  /-- Decider running-time coefficient (`TIME_𝒟(n)`). -/
  D : ℕ
  /-- Degree of both running times in the size of the input. -/
  k : ℕ
  /-- Length beyond which the decider rejects an answer (`B_𝒟(n)`). -/
  B : ℕ

namespace Budget

/-- The budget with the same bound `z` on every quantity, at degree `k`. -/
def uniform (z k : ℕ) : Budget := ⟨z, z, z, k, z⟩

@[simp] theorem uniform_S (z k : ℕ) : (uniform z k).S = z := rfl
@[simp] theorem uniform_d (z k : ℕ) : (uniform z k).d = z := rfl
@[simp] theorem uniform_D (z k : ℕ) : (uniform z k).D = z := rfl
@[simp] theorem uniform_k (z k : ℕ) : (uniform z k).k = k := rfl
@[simp] theorem uniform_B (z k : ℕ) : (uniform z k).B = z := rfl

/-- Pointwise comparison of budgets. -/
def Le (R R' : Budget) : Prop :=
  R.S ≤ R'.S ∧ R.d ≤ R'.d ∧ R.D ≤ R'.D ∧ R.k ≤ R'.k ∧ R.B ≤ R'.B

theorem Le.refl (R : Budget) : R.Le R := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

end Budget

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- `V` respects the budget `R` at index `n`: its sampler runs within `R.S` at degree `R.k`,
its questions have dimension at most `R.d`, its decider runs within `R.D` at degree `R.k`, and
its decider rejects every answer longer than `R.B`. -/
def Within (n : ℕ) (R : Budget) : Prop :=
  V.sampler.TimeBoundAt n R.S R.k ∧ V.sampler.dim n ≤ R.d ∧
    V.decider.TimeBoundAt n R.D R.k ∧ V.RejectsLong n R.B

variable {V}

theorem RejectsLong.mono {n T T' : ℕ} (hT : T ≤ T') (h : V.RejectsLong n T) :
    V.RejectsLong n T' := fun x y a b hab =>
  h x y a b (by omega)

theorem Within.mono {n : ℕ} {R R' : Budget} (h : V.Within n R) (hle : R.Le R') :
    V.Within n R' :=
  ⟨h.1.mono hle.1 hle.2.2.2.1, h.2.1.trans hle.2.1, h.2.2.1.mono hle.2.2.1 hle.2.2.2.1,
    RejectsLong.mono hle.2.2.2.2 h.2.2.2⟩

theorem Within.sampler_time {n : ℕ} {R : Budget} (h : V.Within n R) :
    V.sampler.TimeBoundAt n R.S R.k := h.1

theorem Within.sampler_dim {n : ℕ} {R : Budget} (h : V.Within n R) :
    V.sampler.dim n ≤ R.d := h.2.1

theorem Within.decider_time {n : ℕ} {R : Budget} (h : V.Within n R) :
    V.decider.TimeBoundAt n R.D R.k := h.2.2.1

theorem Within.rejectsLong {n : ℕ} {R : Budget} (h : V.Within n R) :
    V.RejectsLong n R.B := h.2.2.2

/-- A verifier respecting a budget has, at any larger answer bound, the same value in every
model as at the budget's answer bound. -/
theorem Within.val_eq (ω : ValueModel) {n : ℕ} {R : Budget} (h : V.Within n R) {T : ℕ}
    (hT : R.B ≤ T) : V.val ω n T = V.val ω n R.B :=
  V.val_eq_of_rejects ω hT h.rejectsLong

/-- A verifier respecting a budget has, at any larger answer bound, the same value as at the
budget's answer bound. -/
theorem Within.valStar_eq {n : ℕ} {R : Budget} (h : V.Within n R) {T : ℕ} (hT : R.B ≤ T) :
    V.valStar n T = V.valStar n R.B :=
  h.val_eq .tensor hT

end Verifier

end MIPRE

end

/- MIPRE.Foundations.Cost.Fold -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The closure library, part IV: folds over lists

The generic iteration combinator of the library, `PolyTimeFun.foldl`: a fold of a
polynomial-time body over a list is polynomial-time provided the accumulator grows by at
most an additive polynomial in the element at each step (the Cobham condition
`esize (F (s, a)) ≤ esize s + B (esize a)`), and from it `cons`, `casesList`, `map`, `zip`,
`append`, `replicate` and `reverse` (`planning/succinct-cook-levin.md`, S3). Every
combinator's `toFun` is the corresponding `List` function, so that a program assembled
from them is *defined* by its mathematical meaning and only its time bound is inherited.

Lists of an arbitrary encodable type encode as `cons`-chains of the encodings
(`instSizedEncodingList`, at low priority so that the existing instances for bit strings
and gate lists are still found first; they agree definitionally).
-/

namespace MIPRE.Cost

open Polynomial

/-! ## Lists of encodable values -/

/-- Lists encode elementwise, as `cons`-chains. -/
instance (priority := low) instSizedEncodingList {α : Type*} [SizedEncoding α] :
    SizedEncoding (List α) where
  encode := Data.ofList encode
  decode := Data.toList? decode
  decode_encode := Data.toList?_ofList SizedEncoding.decode_encode

section ListEnc

variable {α : Type*} [SizedEncoding α]

theorem encode_list_nil : (encode ([] : List α) : Data) = .nil := rfl

theorem encode_list_cons (a : α) (l : List α) :
    (encode (a :: l) : Data) = .cons (encode a) (encode l) := rfl

theorem encode_list_eq_list (l : List α) : (encode l : Data) = Data.list (l.map encode) :=
  Data.ofList_eq_list _ _

@[simp] theorem esize_list_nil : esize ([] : List α) = 1 := rfl

@[simp] theorem esize_list_cons (a : α) (l : List α) :
    esize (a :: l) = esize a + esize l + 1 := rfl

theorem esize_mem_le {a : α} {l : List α} (h : a ∈ l) : esize a + 1 ≤ esize l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [esize_list_cons]; omega
    · have := ih h; simp only [esize_list_cons]; omega

theorem length_le_esize_list (l : List α) : l.length ≤ esize l :=
  Data.length_le_size_ofList _ l

theorem esize_list_append (l₁ l₂ : List α) : esize (l₁ ++ l₂) + 1 = esize l₁ + esize l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, esize_list_cons]; omega

theorem esize_list_reverse (l : List α) : esize l.reverse = esize l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := esize_list_append l.reverse [a]
    simp only [List.reverse_cons, esize_list_cons, esize_list_nil] at this ⊢
    omega

end ListEnc

/-! ## Program layer: the fold loop -/

namespace Prog

/-- The body of the fold loop of `F`: on the state `cons xs acc`, stop with `acc` if `xs` is
empty; otherwise bind `acc' := F (acc, head xs)` and continue with `cons (tail xs) acc'`. -/
def foldBody (F : Prog) : Prog :=
  .elim 0 .nil (.elim 0 (.cons .nil (.var 1))
    (.let_ (.let_ (.cons (.var 3) (.var 0)) F)
      (.cons (.cons .nil .nil) (.cons (.var 2) (.var 0)))))

theorem foldBody_wellScoped {F : Prog} (hF : F.WellScoped 1) : (foldBody F).WellScoped 1 := by
  simp [foldBody, WellScoped, hF.mono (show 1 ≤ 1 + 2 + 2 + 1 by omega) F]

theorem foldBody_stop {F : Prog} (acc : Data) :
    Eval [.cons .nil acc] (foldBody F) (.cons .nil acc) (acc.size + 5) := by
  have e := Eval.elim_cons (env := [Data.cons .nil acc]) (i := 0) (n := .nil) (a := .nil) (b := acc)
    (by simp)
    (Eval.elim_nil (i := 0)
      (c := .let_ (.let_ (.cons (.var 3) (.var 0)) F)
        (.cons (.cons .nil .nil) (.cons (.var 2) (.var 0)))) (by simp)
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := acc) (by simp))))
  exact e.cast_cost (by omega)

theorem foldBody_step {F : Prog} (hF : F.WellScoped 1) (h rest acc acc' : Data) (t : ℕ)
    (hrun : Eval [.cons acc h] F acc' t) :
    Eval [.cons (.cons h rest) acc] (foldBody F)
      (.cons (.cons .nil .nil) (.cons rest acc'))
      (acc.size + h.size + rest.size + acc'.size + t + 14) := by
  have e := Eval.elim_cons (env := [Data.cons (.cons h rest) acc]) (i := 0) (n := .nil)
    (a := .cons h rest) (b := acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.var 1)) (a := h) (b := rest) (by simp)
      (Eval.let_
        (Eval.let_
          (Eval.cons (Eval.var_of_get (i := 3) (v := acc) (by simp))
            (Eval.var_of_get (i := 0) (v := h) (by simp)))
          (Eval.append_of_wellScoped hrun hF _))
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.cons (Eval.var_of_get (i := 2) (v := rest) (by simp))
            (Eval.var_of_get (i := 0) (v := acc') (by simp))))))
  exact e.cast_cost (by omega)

end Prog

/-! ## Function layer -/

namespace PolyTimeFun

variable {α β γ σ : Type*} [SizedEncoding α] [SizedEncoding β] [SizedEncoding γ] [SizedEncoding σ]

/-- The step function of a fold, as a binary function. -/
abbrev step (F : PolyTimeFun (σ × α) σ) (s : σ) (a : α) : σ := F (s, a)

/-- The size bound along a fold under the additive Cobham condition: after consuming `pre`,
the accumulator has size at most `esize s₀ + |pre| · B (esize l)` whenever the elements of
`pre` are elements of `l`. -/
theorem foldl_esize_le (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ)
    (hB : ∀ s a, esize (F (s, a)) ≤ esize s + B.eval (esize a)) (l : List α) (s₀ : σ) :
    ∀ pre : List α, pre ⊆ l →
      esize (pre.foldl F.step s₀) ≤ esize s₀ + pre.length * B.eval (esize l) := by
  intro pre hpre
  induction pre generalizing s₀ with
  | nil => simp
  | cons a pre ih =>
    have ha : a ∈ l := hpre (List.mem_cons_self ..)
    have hpre' : pre ⊆ l := fun x hx => hpre (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (F.step s₀ a) hpre').trans ?_
    have h1 : esize (F.step s₀ a) ≤ esize s₀ + B.eval (esize a) := hB s₀ a
    have h2 := polynomial_eval_mono B (show esize a ≤ esize l by have := esize_mem_le ha; omega)
    rw [Nat.succ_mul]
    omega

/-- **The Cobham condition** for folding `F` over a list: along the fold of any list `l` from
any `s₀`, the accumulator has size at most `B (esize (l, s₀))`. -/
def FoldBounded (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ) : Prop :=
  ∀ (l : List α) (s₀ : σ) (pre xs : List α), l = pre ++ xs →
    esize (pre.foldl F.step s₀) ≤ B.eval (esize (l, s₀))

/-- The additive condition — each step grows the accumulator by at most `B (esize a)` — is a
Cobham condition with the bound `X + X · B`. -/
theorem foldBounded_of_additive (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ)
    (hB : ∀ s a, esize (F (s, a)) ≤ esize s + B.eval (esize a)) :
    FoldBounded F (X + X * B) := by
  intro l s₀ pre xs hl
  refine (foldl_esize_le F B hB l s₀ pre (by rw [hl]; exact List.subset_append_left _ _)).trans ?_
  have hpl : pre.length ≤ esize (l, s₀) := by
    have := congrArg List.length hl
    have := length_le_esize_list l
    simp only [List.length_append, esize_prod] at *; omega
  have hsN : esize s₀ ≤ esize (l, s₀) := by simp only [esize_prod]; omega
  have hBl : B.eval (esize l) ≤ B.eval (esize (l, s₀)) :=
    polynomial_eval_mono B (by simp only [esize_prod]; omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  exact Nat.add_le_add hsN (Nat.mul_le_mul hpl hBl)

/-- The per-iteration cost bound of the fold loop, as a polynomial in `esize (l, s₀)`. -/
noncomputable def foldStepBound (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ) : Polynomial ℕ :=
  F.timeBound.comp (B + X + 1) + 2 * B + 3 * X + C 14

/-- **Folding a polynomial-time body over a list**, under the Cobham condition `FoldBounded F B`:
`foldl F B hB (l, s₀) = l.foldl (fun s a => F (s, a)) s₀`. The loop state is the input pair
itself. -/
noncomputable def foldl (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ) (hB : FoldBounded F B) :
    PolyTimeFun (List α × σ) σ where
  toFun p := p.1.foldl F.step p.2
  code := .loop (Prog.foldBody F.code)
  closed := ⟨Nat.zero_lt_one, Prog.foldBody_wellScoped F.closed⟩
  timeBound := (X + 1) * (foldStepBound F B + 1)
  computes p := by
    obtain ⟨l, s₀⟩ := p
    set N := esize (l, s₀) with hN
    have hlN : esize l ≤ N := by simp only [hN, esize_prod]; omega
    have hsN : esize s₀ ≤ N := by simp only [hN, esize_prod]; omega
    have hacc : ∀ pre xs : List α, l = pre ++ xs →
        esize (pre.foldl F.step s₀) ≤ B.eval N := fun pre xs hl => hB l s₀ pre xs hl
    -- the loop
    have key := Eval.loop_of_invariant (Prog.foldBody_wellScoped F.closed) []
      (fun s => ∃ pre xs : List α, l = pre ++ xs ∧
        s = .cons (encode xs) (encode (pre.foldl F.step s₀)))
      (fun s => match s with | .cons xs _ => xs.size | .nil => 0)
      (fun r => r = encode (l.foldl F.step s₀))
      ((foldStepBound F B).eval N) ?_ (.cons (encode l) (encode s₀)) ⟨[], l, by simp, by simp⟩
    · obtain ⟨r, t, ht, rfl, hrun⟩ := key
      refine ⟨t, ?_, hrun⟩
      refine ht.trans ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have : (encode l : Data).size + 1 ≤ N + 1 := by
        show esize l + 1 ≤ N + 1; omega
      exact Nat.mul_le_mul this le_rfl
    · rintro s ⟨pre, xs, hl, rfl⟩
      rcases xs with _ | ⟨a, xs⟩
      · left
        refine ⟨_, _, ?_, Prog.foldBody_stop _, by rw [hl, List.append_nil]⟩
        have := hacc pre [] hl
        simp only [foldStepBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
        show esize (pre.foldl F.step s₀) + 5 ≤ _
        omega
      · right
        obtain ⟨t, ht, hrun⟩ := F.computes (pre.foldl F.step s₀, a)
        refine ⟨.nil, .nil, _, _, ?_, Prog.foldBody_step F.closed _ _ _ _ t hrun,
          ⟨pre ++ [a], xs, by rw [hl, List.append_assoc, List.singleton_append], ?_⟩, ?_⟩
        · -- the cost of the step
          have h1 := hacc pre (a :: xs) hl
          have h2 := hacc (pre ++ [a]) xs (by rw [hl, List.append_assoc, List.singleton_append])
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h2
          have ha : esize a + 1 ≤ esize l := esize_mem_le (by rw [hl]; simp)
          have hxs : esize xs ≤ esize l := by
            have := esize_list_append pre (a :: xs); rw [← hl] at this
            simp only [esize_list_cons] at this; omega
          have hF : t ≤ F.timeBound.eval (B.eval N + N + 1) := by
            refine ht.trans (polynomial_eval_mono _ ?_)
            simp only [esize_prod]; omega
          simp only [foldStepBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
          change esize (pre.foldl F.step s₀) + esize a + esize xs + esize (F.step _ a) + t + 14 ≤ _
          omega
        · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
        · show (encode xs : Data).size < (encode (a :: xs) : Data).size
          rw [encode_list_cons]; simp only [Data.size_cons]; omega

@[simp] theorem foldl_apply (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ) (hB : FoldBounded F B)
    (l : List α) (s₀ : σ) : foldl F B hB (l, s₀) = l.foldl (fun s a => F (s, a)) s₀ := rfl

/-- Folding under the additive condition. -/
noncomputable def foldlAdd (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ)
    (hB : ∀ s a, esize (F (s, a)) ≤ esize s + B.eval (esize a)) : PolyTimeFun (List α × σ) σ :=
  foldl F (X + X * B) (foldBounded_of_additive F B hB)

@[simp] theorem foldlAdd_apply (F : PolyTimeFun (σ × α) σ) (B : Polynomial ℕ)
    (hB : ∀ s a, esize (F (s, a)) ≤ esize s + B.eval (esize a)) (l : List α) (s₀ : σ) :
    foldlAdd F B hB (l, s₀) = l.foldl (fun s a => F (s, a)) s₀ := rfl

/-! ## Derived combinators -/

/-- Replacing the function of a `PolyTimeFun` by an extensionally equal one. -/
noncomputable def congr (F : PolyTimeFun α β) (f : α → β) (h : ∀ a, F a = f a) :
    PolyTimeFun α β where
  toFun := f
  code := F.code
  closed := F.closed
  timeBound := F.timeBound
  computes a := h a ▸ F.computes a

@[simp] theorem congr_apply (F : PolyTimeFun α β) (f : α → β) (h : ∀ a, F a = f a) (a : α) :
    congr F f h a = f a := rfl

/-- A function whose output encodes exactly as its input is computed by `var 0`. -/
noncomputable def ofEncodeEq (f : α → β) (h : ∀ a, (encode (f a) : Data) = encode a) :
    PolyTimeFun α β where
  toFun := f
  code := .var 0
  closed := Nat.zero_lt_one
  timeBound := X + 1
  computes a := ⟨esize a + 1, by simp, by rw [h]; exact Eval.var _ _⟩

@[simp] theorem ofEncodeEq_apply (f : α → β) (h : ∀ a, (encode (f a) : Data) = encode a) (a : α) :
    ofEncodeEq f h a = f a := rfl

/-- Retyping the output: a function whose values encode as the values of `F` is computed by
the program of `F`. -/
noncomputable def cast (F : PolyTimeFun α β) (f : α → γ)
    (h : ∀ a, (encode (f a) : Data) = encode (F a)) : PolyTimeFun α γ where
  toFun := f
  code := F.code
  closed := F.closed
  timeBound := F.timeBound
  computes a := by
    obtain ⟨t, ht, e⟩ := F.computes a
    exact ⟨t, ht, by rw [h]; exact e⟩

@[simp] theorem cast_apply (F : PolyTimeFun α β) (f : α → γ)
    (h : ∀ a, (encode (f a) : Data) = encode (F a)) (a : α) : cast F f h a = f a := rfl

/-- Consing. -/
noncomputable def cons (F : PolyTimeFun α β) (G : PolyTimeFun α (List β)) :
    PolyTimeFun α (List β) where
  toFun a := F a :: G a
  code := .cons F.code G.code
  closed := ⟨F.closed, G.closed⟩
  timeBound := F.timeBound + G.timeBound + 1
  computes a := by
    obtain ⟨t₁, h₁, e₁⟩ := F.computes a
    obtain ⟨t₂, h₂, e₂⟩ := G.computes a
    refine ⟨t₁ + t₂ + 1, ?_, Eval.cons e₁ e₂⟩
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega

@[simp] theorem cons_apply (F : PolyTimeFun α β) (G : PolyTimeFun α (List β)) (a : α) :
    F.cons G a = F a :: G a := rfl

/-- Reversal. -/
noncomputable def reverse : PolyTimeFun (List α) (List α) where
  toFun := List.reverse
  code := Prog.revProg
  closed := Prog.revProg_wellScoped
  timeBound := (X + 2) * (X + 13)
  computes l := by
    obtain ⟨t, ht, hrun⟩ := Prog.revProg_runs (l.map encode)
    refine ⟨t, ?_, ?_⟩
    · refine ht.trans ?_
      have h1 := length_le_esize_list l
      have h2 : (Data.list (l.map encode)).size = esize l := by
        rw [esize, encode_list_eq_list]
      simp only [List.length_map, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, h2]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [encode_list_eq_list, encode_list_eq_list, List.map_reverse]
      exact hrun

@[simp] theorem reverse_apply (l : List α) : (reverse : PolyTimeFun (List α) (List α)) l = l.reverse :=
  rfl

/-- Case analysis on a list: the function of `casesList`. -/
def casesListFun (N : α → β) (K : α × (γ × List γ) → β) : α × List γ → β
  | (a, []) => N a
  | (a, h :: t) => K (a, (h, t))

/-- Case analysis on a list component: `casesList N K (a, [])` is `N a` and
`casesList N K (a, h :: t)` is `K (a, (h, t))`. -/
noncomputable def casesList (N : PolyTimeFun α β) (K : PolyTimeFun (α × (γ × List γ)) β) :
    PolyTimeFun (α × List γ) β where
  toFun := casesListFun N K
  code := .elim 0 .nil (.elim 1 (Prog.callVar 0 N.code)
    (.let_ (.cons (.var 2) (.cons (.var 0) (.var 1))) K.code))
  closed := by
    simp [Prog.WellScoped, Prog.callVar, N.closed.mono (show 1 ≤ 4 by omega) _,
      K.closed.mono (show 1 ≤ 6 by omega) _]
  timeBound := X + N.timeBound + K.timeBound + Polynomial.C 6
  computes p := by
    obtain ⟨a, l⟩ := p
    rcases l with _ | ⟨h, t⟩
    · obtain ⟨t₀, ht₀, e₀⟩ := N.computes a
      have hm := polynomial_eval_mono N.timeBound (show esize a ≤ esize a + 1 + 1 by omega)
      refine ⟨(esize a + 1 + t₀ + 1) + 1 + 1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod,
          esize_list_nil]
        omega
      · refine Eval.elim_cons (env := [encode (a, [])]) (i := 0) (a := encode a)
          (b := encode ([] : List γ)) (by simp [encode_prod]) ?_
        refine Eval.elim_nil (i := 1) (by simp [encode_list_nil]) ?_
        exact Prog.callVar_eval (i := 0) N.closed (by simp) e₀
    · obtain ⟨t₀, ht₀, e₀⟩ := K.computes (a, (h, t))
      simp only [esize_prod] at ht₀
      refine ⟨((esize a + 1 + ((esize h + 1) + (esize t + 1) + 1) + 1) + t₀ + 1) + 1 + 1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod,
          esize_list_cons]
        omega
      · refine Eval.elim_cons (env := [encode (a, h :: t)]) (i := 0) (a := encode a)
          (b := encode (h :: t)) (by simp [encode_prod]) ?_
        refine Eval.elim_cons (i := 1) (a := encode h) (b := encode t)
          (by simp [encode_list_cons]) ?_
        refine Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := encode a) (by simp))
          (Eval.cons (Eval.var_of_get (i := 0) (v := encode h) (by simp))
            (Eval.var_of_get (i := 1) (v := encode t) (by simp)))) ?_
        exact Eval.append_of_wellScoped (e₀ : Eval [encode (a, (h, t))] K.code _ t₀) K.closed _

@[simp] theorem casesList_nil (N : PolyTimeFun α β) (K : PolyTimeFun (α × (γ × List γ)) β) (a : α) :
    casesList N K (a, []) = N a := rfl

@[simp] theorem casesList_cons (N : PolyTimeFun α β) (K : PolyTimeFun (α × (γ × List γ)) β)
    (a : α) (h : γ) (t : List γ) : casesList N K (a, h :: t) = K (a, (h, t)) := rfl

end PolyTimeFun

/-! ## The list functions underlying the combinators -/

section ListLemmas

variable {α β : Type*}

/-- The fold underlying `map`. -/
theorem foldl_cons_map (f : α → β) (l : List α) (init : List β) :
    (l.foldl (fun acc a => f a :: acc) init).reverse = init.reverse ++ l.map f := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp

/-- The fold underlying `append`. -/
theorem foldl_cons_reverse (l₁ l₂ : List α) :
    l₁.reverse.foldl (fun acc a => a :: acc) l₂ = l₁ ++ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => rfl
  | cons a l ih => simp [List.foldl_append, ih]

/-- The step of the zip fold: on the state `(l₂, acc)` and the element `a`, consume the head
of `l₂`. -/
def zipStep (s : List β × List (α × β)) (a : α) : List β × List (α × β) :=
  match s.1 with
  | [] => ([], s.2)
  | b :: l₂ => (l₂, (a, b) :: s.2)

theorem foldl_zipStep_nil (l : List α) (acc : List (α × β)) :
    l.foldl zipStep ([], acc) = ([], acc) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem foldl_zipStep (l₁ : List α) (l₂ : List β) (acc : List (α × β)) :
    ((l₁.foldl zipStep (l₂, acc)).2).reverse = acc.reverse ++ l₁.zip l₂ := by
  induction l₁ generalizing l₂ acc with
  | nil => simp
  | cons a l₁ ih =>
    rcases l₂ with _ | ⟨b, l₂⟩
    · simp only [List.foldl_cons, zipStep, List.zip_nil_right, List.append_nil, foldl_zipStep_nil]
    · simp [List.foldl_cons, zipStep, ih]

/-- The fold underlying `replicate`: the state carries the value to replicate. -/
theorem foldl_replicate (u : List Unit) (acc : List β) (b : β) :
    (u.foldl (fun (s : List β × β) (_ : Unit) => (s.2 :: s.1, s.2)) (acc, b)) =
      (List.replicate u.length b ++ acc, b) := by
  induction u generalizing acc with
  | nil => rfl
  | cons _ u ih => rw [List.foldl_cons, ih, List.length_cons, List.replicate_succ', List.append_assoc]; rfl

end ListLemmas

namespace PolyTimeFun

variable {α β γ : Type*} [SizedEncoding α] [SizedEncoding β] [SizedEncoding γ]

/-- Mapping a polynomial-time function over a list. -/
noncomputable def map (F : PolyTimeFun α β) : PolyTimeFun (List α) (List β) :=
  congr (reverse.comp ((foldlAdd (cons (F.comp snd) fst) (F.timeBound + 1) (by
      intro s a
      have := F.esize_apply_le a
      simp only [cons_apply, comp_apply, snd_apply, fst_apply, esize_list_cons,
        Polynomial.eval_add, Polynomial.eval_one]
      omega)).comp ((id _).pair (const []))))
    (fun l => l.map F) (by
      intro l
      simp only [comp_apply, reverse_apply, foldlAdd_apply, cons_apply, snd_apply, fst_apply,
        pair_apply, id_apply, const_apply]
      exact foldl_cons_map F l [])

@[simp] theorem map_apply (F : PolyTimeFun α β) (l : List α) : map F l = l.map F := rfl

/-- Appending. -/
noncomputable def append : PolyTimeFun (List α × List α) (List α) :=
  congr ((foldlAdd (cons snd fst) (X + 1) (by
      intro s a
      simp only [cons_apply, snd_apply, fst_apply, esize_list_cons, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)).comp ((reverse.comp fst).pair snd))
    (fun p => p.1 ++ p.2) (by
      rintro ⟨l₁, l₂⟩
      simp only [comp_apply, foldlAdd_apply, cons_apply, snd_apply, fst_apply, pair_apply,
        reverse_apply]
      exact foldl_cons_reverse l₁ l₂)

@[simp] theorem append_apply (p : List α × List α) :
    (append : PolyTimeFun (List α × List α) (List α)) p = p.1 ++ p.2 := rfl

/-- The zip step as a polynomial-time function. -/
noncomputable def zipStepF : PolyTimeFun ((List β × List (α × β)) × α) (List β × List (α × β)) :=
  congr ((casesList ((const []).pair snd)
      ((snd.comp snd).pair (cons ((fst.comp fst).pair (fst.comp snd)) (snd.comp fst)))).comp
      ((snd.pair (snd.comp fst)).pair (fst.comp fst)))
    (fun p => zipStep p.1 p.2) (by
      rintro ⟨⟨l₂, acc⟩, a⟩
      rcases l₂ with _ | ⟨b, l₂⟩ <;> simp [zipStep])

@[simp] theorem zipStepF_apply (p : (List β × List (α × β)) × α) : zipStepF p = zipStep p.1 p.2 :=
  rfl

/-- Zipping two lists. -/
noncomputable def zip : PolyTimeFun (List α × List β) (List (α × β)) :=
  congr (reverse.comp (snd.comp ((foldlAdd zipStepF (X + 2) (by
      rintro ⟨l₂, acc⟩ a
      rcases l₂ with _ | ⟨b, l₂⟩
      · simp only [zipStepF_apply, zipStep, esize_prod, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_ofNat]
        omega
      · simp only [zipStepF_apply, zipStep, esize_prod, esize_list_cons, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_ofNat]
        omega)).comp (fst.pair (snd.pair (const []))))))
    (fun p => p.1.zip p.2) (by
      rintro ⟨l₁, l₂⟩
      simp only [comp_apply, reverse_apply, snd_apply, foldlAdd_apply, pair_apply, fst_apply,
        const_apply, zipStepF_apply]
      exact foldl_zipStep l₁ l₂ [])

@[simp] theorem zip_apply (p : List α × List β) :
    (zip : PolyTimeFun (List α × List β) (List (α × β))) p = p.1.zip p.2 := rfl

end PolyTimeFun

/-! ## Unary numerals as lists of units -/

/-- The unit encodes as the atom, so that a list of `n` units is the unary numeral
`Data.ofNat n`. -/
instance : SizedEncoding Unit where
  encode _ := .nil
  decode _ := some ()
  decode_encode _ := rfl

/-- Unary numerals: lists of units. -/
abbrev Unary := List Unit

/-- The unary numeral of `n`. -/
def unary (n : ℕ) : Unary := List.replicate n ()

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

theorem encode_unary (n : ℕ) : (encode (unary n) : Data) = Data.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unary, List.replicate_succ, encode_list_cons, ← unary, ih]; rfl

@[simp] theorem esize_unary (n : ℕ) : esize (unary n) = 2 * n + 1 := by
  rw [esize, encode_unary, Data.size_ofNat]

theorem unary_add (a b : ℕ) : unary (a + b) = unary a ++ unary b := by
  rw [unary, unary, unary, List.replicate_add]

theorem unary_length (u : Unary) : unary u.length = u := by
  induction u with
  | nil => rfl
  | cons _ u ih => rw [List.length_cons, unary, List.replicate_succ, ← unary, ih]

namespace PolyTimeFun

variable {α β γ : Type*} [SizedEncoding α] [SizedEncoding β] [SizedEncoding γ]

/-- The length of a list, in unary. -/
noncomputable def length : PolyTimeFun (List α) Unary :=
  congr (map (const ())) (fun l => unary l.length) (by
    intro l; simp only [map_apply, unary]
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.replicate_succ, ih])

@[simp] theorem length_apply (l : List α) : (length : PolyTimeFun (List α) Unary) l = unary l.length :=
  rfl

/-- `replicate (u, b) = List.replicate |u| b`, by a fold over the unary numeral `u` whose state
carries `b`. -/
noncomputable def replicate : PolyTimeFun (Unary × β) (List β) :=
  congr (fst.comp ((foldl (α := Unit) ((cons (snd.comp fst) (fst.comp fst)).pair (snd.comp fst))
      ((X + 1) * X) (by
        intro l s₀ pre xs hl
        obtain ⟨acc, b⟩ := s₀
        have hpre : pre.length ≤ l.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have hlen := length_le_esize_list l
        have hf : List.foldl (((cons (snd.comp fst) (fst.comp fst)).pair (snd.comp fst)).step)
            (acc, b) pre = (List.replicate pre.length b ++ acc, b) := foldl_replicate pre acc b
        rw [hf]
        have hr : ∀ k, esize (List.replicate k b ++ acc) ≤ k * (esize b + 1) + esize acc := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            simp only [List.replicate_succ, List.cons_append, esize_list_cons]
            rw [Nat.succ_mul]; omega
        have := hr pre.length
        set N := esize (l, (acc, b)) with hN
        have hNe : N = esize l + (esize acc + esize b + 1) + 1 := by simp [hN]
        have hk : pre.length * (esize b + 1) ≤ N * N :=
          Nat.mul_le_mul (by omega) (by omega)
        simp only [esize_prod, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        have hm : (N + 1) * N = N * N + N := Nat.succ_mul _ _
        omega)).comp ((fst (α := Unary) (β := β)).pair ((const []).pair snd))))
    (fun p => List.replicate p.1.length p.2) (by
      rintro ⟨u, b⟩
      have hf : List.foldl (((cons (snd.comp fst) (fst.comp fst)).pair (snd.comp fst)).step)
          ([], b) u = (List.replicate u.length b ++ [], b) := foldl_replicate u [] b
      show (List.foldl _ ([], b) u).1 = _
      rw [hf, List.append_nil])

@[simp] theorem replicate_apply (p : Unary × β) : replicate p = List.replicate p.1.length p.2 := rfl

/-- Mapping with a parameter: `mapWith F (l, c) = l.map (fun a => F (a, c))`, by zipping `l`
with copies of `c`. -/
noncomputable def mapWith (F : PolyTimeFun (α × β) γ) : PolyTimeFun (List α × β) (List γ) :=
  congr ((map F).comp (zip.comp (fst.pair (replicate.comp ((length.comp fst).pair snd)))))
    (fun p => p.1.map fun a => F (a, p.2)) (by
      rintro ⟨l, c⟩
      simp only [comp_apply, map_apply, zip_apply, pair_apply, fst_apply, snd_apply, length_apply,
        replicate_apply, length_unary]
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.map_cons, ih])

@[simp] theorem mapWith_apply (F : PolyTimeFun (α × β) γ) (p : List α × β) :
    mapWith F p = p.1.map fun a => F (a, p.2) := rfl

end PolyTimeFun

end MIPRE.Cost

end

/- MIPRE.Tailored.Verifier -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Tailored normal form verifiers

Paper II of the Aldous–Lyons track (Bowen–Chapman–Vidick, arXiv:2501.00173), §2.6
(II:1630–1832). A *tailored normal form verifier* is four machines `(S, L, LP, D)`: a
conditionally linear sampler, an answer-length calculator, a linear-constraints processor, and
the fixed canonical decider. Here the canonical decider is not a field — it is the same for
every verifier (`TailoredGame.Accepts`) — so a `TailoredVerifier ℓ` is the other three:

* `sampler`, a `CL.Sampler ℓ`, as in `MIPRE.Verifier`;
* `len`, the answer-length calculator: on `encode (n, x, κ)` it outputs the number `ℓ^κ(x)` of
  readable (`κ = false`) or linear (`κ = true`) variables at the question `x` of the `n`-th game
  (`LenIs`);
* `lp`, the linear-constraints processor: on `encode (n, x, y, a^R, b^R)` it outputs the list of
  constraints `L_xy(a^R, b^R)` (`LpIs`).

Both are closed programs whose input starts with the index `n`, so the structure
`MIPRE.Decider` and its running-time bound `Decider.TimeBoundAt` serve for them; only the
decider's notion of acceptance does not apply. Their outputs are read *totally*, so that no
output is malformed and the canonical decider, which has to read them, needs no validity
check: a length in unary, as the paper writes it (II:1781) — the length of the output's spine,
`(Cost.Data.spineList d).length` — and a constraint list by `Cost.Data.bitsListD`, which on
the encoding of a list of bit strings is that list. The length bound is still a separate clause
(`LenBound`), in `IsBounded` and in the budgets, though the running time bounds a unary
output.

* `TailoredVerifier.tgame n`: the `n`-th game `𝒱_n`, a `TailoredGame` on the sampler's questions,
  read off the programs: a question at which `len` does not halt, or a pair at which `lp` does
  not, gets the constraint list that rejects everything, as a timeout is a rejection in the
  paper. The programs being deterministic, the choices made in reading them off are immaterial.
* `valStar n`, `HasPerfectZPC n`: the value of `𝒱_n`, and the completeness notion of the track,
  a perfect Z-aligned permutation strategy commuting along edges of the doubled game — what
  `Verifier.HasPerfectPCC` is for the existing pipeline.
* `IsBounded λ` (II:1800) and `Within n R`: the paper's `λ`-boundedness and the budgets of the
  stage contracts, in the relative-cost reading of `MIPRE.Verifier.IsBounded`, with the length
  clause added.

`TailoredVerifier.ofTNFV` (`MIPRE.Tailored.OfTNFV`) packages a tailored verifier as a
`MIPRE.Verifier`, the canonical decider written as a program (`MIPRE.Tailored.Canonical`).
-/

namespace MIPRE.Cost.Data

/-! ## Total readings of data -/

/-- The elements along the right spine: the list a datum encodes, every datum encoding one. -/
def spineList : Data → List Data
  | nil => []
  | cons a d => a :: spineList d

@[simp] theorem spineList_nil : spineList nil = [] := rfl

@[simp] theorem spineList_cons (a d : Data) : spineList (cons a d) = a :: spineList d := rfl

theorem ofList_id_spineList (d : Data) : ofList id (spineList d) = d := by
  induction d with
  | nil => rfl
  | cons a d _ ih => simp [ofList, ih]

theorem spineList_ofList {α : Type*} (f : α → Data) (l : List α) :
    spineList (ofList f l) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ofList, ih]

/-- A length written in unary is read back. -/
theorem length_spineList_ofNat (k : ℕ) : (spineList (ofNat k)).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ofNat, ih]

/-- A datum read as a bit: `nil` is `false`, a node `true`. -/
def bitD : Data → Bool
  | nil => false
  | cons _ _ => true

@[simp] theorem bitD_ofBool (b : Bool) : bitD (ofBool b) = b := by cases b <;> rfl

/-- A datum read as a bit string: its spine, elementwise. -/
def bitsD (d : Data) : BitStr := (spineList d).map bitD

/-- A datum read as a list of bit strings. -/
def bitsListD (d : Data) : List BitStr := (spineList d).map bitsD

theorem bitsD_encode (s : BitStr) : bitsD (encode s) = s := by
  change (spineList (ofList ofBool s)).map bitD = s
  rw [spineList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun b _ => bitD_ofBool b

theorem bitsListD_encode (cs : List BitStr) : bitsListD (encode cs) = cs := by
  change (spineList (ofList encode cs)).map bitsD = cs
  rw [spineList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id cs]
  exact List.map_congr_left fun s _ => bitsD_encode s

end MIPRE.Cost.Data

namespace MIPRE.Tailored

open Cost

/-! ## The answer-length calculator and the linear-constraints processor -/

/-- The answer-length calculator `L` outputs `k` on `(n, x, κ)`: `ℓ^κ(x) = k` at the question
`x` of the `n`-th game, readable for `κ = false`, linear for `κ = true` — read in unary, as the
length of the spine of `L`'s output (II:1781). -/
def LenIs (L : Decider) (n : ℕ) (x : BitStr) (κ : Bool) (k : ℕ) : Prop :=
  ∃ t d, L.prog.Runs (encode (n, x, κ)) d t ∧ (Data.spineList d).length = k

/-- The lengths `L` outputs at index `n` are at most `B`. -/
def LenBound (L : Decider) (n B : ℕ) : Prop := ∀ x κ k, LenIs L n x κ k → k ≤ B

/-- `L` halts on every question of dimension `d` at index `n`: the paper's requirement that the
answer-length calculator never output `error` on the sampler's questions (II:1863). -/
def LenTotal (L : Decider) (n d : ℕ) : Prop :=
  ∀ x : BitStr, x.length = d → ∀ κ, ∃ k, LenIs L n x κ k

/-- The linear-constraints processor `P` outputs the constraint list `cs` on
`(n, x, y, a^R, b^R)`, its output read by `Data.bitsListD`. -/
def LpIs (P : Decider) (n : ℕ) (x y aR bR : BitStr) (cs : List BitStr) : Prop :=
  ∃ t d, P.prog.Runs (encode (n, x, y, aR, bR)) d t ∧ Data.bitsListD d = cs

/-! ## Tailored normal form verifiers -/

/-- A tailored normal form verifier (II:1758), its canonical decider left implicit. -/
structure TailoredVerifier (ℓ : ℕ) where
  /-- The sampler, producing the questions. -/
  sampler : CL.Sampler ℓ
  /-- The answer-length calculator. -/
  len : Decider
  /-- The linear-constraints processor. -/
  lp : Decider

namespace TailoredVerifier

variable {ℓ : ℕ} (V : TailoredVerifier ℓ)

/-- The three programs, what the procedures of the pipeline read. -/
def progs : Prog × Prog × Prog := (V.sampler.prog, V.len.prog, V.lp.prog)

/-- The description length `|𝒱|`, the largest of the three. -/
def size : ℕ := max V.sampler.size (max V.len.size V.lp.size)

/-- The question alphabet of `𝒱_n`: `𝔽₂^{s(n)}`. -/
abbrev Questions (n : ℕ) : Type := Fin (V.sampler.dim n) → CL.𝔽₂

open Classical in
/-- The length `len` outputs on `(n, x, κ)`, and `0` when it does not halt. -/
noncomputable def lenOf (n : ℕ) (x : BitStr) (κ : Bool) : ℕ :=
  if h : ∃ k, LenIs V.len n x κ k then h.choose else 0

/-- `len` halts at the question `x` of index `n`, for both kinds of variables. -/
def LenDefined (n : ℕ) (x : BitStr) : Prop := ∀ κ, ∃ k, LenIs V.len n x κ k

open Classical in
/-- The constraints at `(x, y)`: what `lp` outputs when `len` halts at both questions and `lp`
halts; otherwise the list that rejects everything. -/
noncomputable def consOf (n : ℕ) (x y aR bR : BitStr) : List BitStr :=
  if h : V.LenDefined n x ∧ V.LenDefined n y ∧ ∃ cs, LpIs V.lp n x y aR bR cs then
    h.2.2.choose
  else
    [rejectConstraint (V.lenOf n x false + V.lenOf n x true + V.lenOf n y false +
      V.lenOf n y true)]

/-- The `n`-th game `𝒱_n` (the paper's `def:normal-game` for tailored verifiers): questions
`𝔽₂^{s(n)}` distributed as the sampler prescribes, lengths and constraints as `len` and `lp`
compute them. -/
noncomputable def tgame (n : ℕ) : TailoredGame (V.Questions n) where
  μ := V.sampler.dist n
  μ_nonneg := V.sampler.dist_nonneg n
  μ_sum_one := V.sampler.sum_dist n
  lenR x := V.lenOf n (CL.toBits x) false
  lenL x := V.lenOf n (CL.toBits x) true
  cons x y := V.consOf n (CL.toBits x) (CL.toBits y)

/-- `val*(𝒱_n)`. -/
noncomputable def valStar (n : ℕ) : ℝ := (V.tgame n).valStar

/-- `𝒱_n` has a perfect Z-aligned permutation strategy commuting along edges, on the doubled
question set (Alice asked `(false, x)`, Bob `(true, y)`), the reading of the paper's
completeness clause that `Verifier.HasPerfectPCC` makes for the existing pipeline. -/
def HasPerfectZPC (n : ℕ) : Prop := (V.tgame n).doubled.HasPerfectZPC

/-- `λ`-bounded (II:1800): for `n ≥ 2`, the dimension and the running times of the three
programs are at most `n^λ` — the times at degree `λ` in the size of the input, as in
`MIPRE.Verifier.IsBounded` — the lengths `len` outputs are at most `n^λ` (the paper's unary
output makes this a consequence of the time bound), and `|𝒱| ≤ λ`. -/
def IsBounded (lam : ℕ) : Prop :=
  (∀ n, 2 ≤ n → V.sampler.dim n ≤ n ^ lam ∧ V.sampler.TimeBoundAt n (n ^ lam) lam ∧
    V.len.TimeBoundAt n (n ^ lam) lam ∧ V.lp.TimeBoundAt n (n ^ lam) lam ∧
    LenBound V.len n (n ^ lam)) ∧ V.size ≤ lam

/-- `𝒱` is within the budget `R` at index `n`: the sampler within `R.S` and of dimension at most
`R.d`, the answer-length calculator and the linear-constraints processor within `R.D`, all at
degree `R.k`, and the lengths at most `R.B` — the reading of `MIPRE.Verifier.Within` for
tailored verifiers, the decider's time becoming that of the two programs and its answer bound
the bound on the lengths. -/
def Within (n : ℕ) (R : Budget) : Prop :=
  V.sampler.TimeBoundAt n R.S R.k ∧ V.sampler.dim n ≤ R.d ∧
    V.len.TimeBoundAt n R.D R.k ∧ V.lp.TimeBoundAt n R.D R.k ∧ LenBound V.len n R.B

/-! ## The outputs are determined, and the game by them -/

/-- The answer-length calculator outputs one length: the model is deterministic. -/
theorem _root_.MIPRE.Tailored.LenIs.unique {L : Decider} {n : ℕ} {x : BitStr} {κ : Bool}
    {k k' : ℕ} (h : LenIs L n x κ k) (h' : LenIs L n x κ k') : k = k' := by
  obtain ⟨t, d, hd, rfl⟩ := h
  obtain ⟨t', d', hd', rfl⟩ := h'
  obtain ⟨rfl, -⟩ := Eval.deterministic hd hd'
  rfl

/-- The linear-constraints processor outputs one list of constraints. -/
theorem _root_.MIPRE.Tailored.LpIs.unique {P : Decider} {n : ℕ} {x y aR bR : BitStr}
    {cs cs' : List BitStr} (h : LpIs P n x y aR bR cs) (h' : LpIs P n x y aR bR cs') :
    cs = cs' := by
  obtain ⟨t, d, hd, rfl⟩ := h
  obtain ⟨t', d', hd', rfl⟩ := h'
  obtain ⟨rfl, -⟩ := Eval.deterministic hd hd'
  rfl

/-- The constraints at `(x, y)`, when `len` halts at both questions and `lp` outputs `cs`. -/
theorem consOf_eq_of {n : ℕ} {x y aR bR : BitStr} (hx : V.LenDefined n x)
    (hy : V.LenDefined n y) {cs : List BitStr} (h : LpIs V.lp n x y aR bR cs) :
    V.consOf n x y aR bR = cs := by
  have hex : V.LenDefined n x ∧ V.LenDefined n y ∧ ∃ cs, LpIs V.lp n x y aR bR cs :=
    ⟨hx, hy, cs, h⟩
  unfold consOf
  rw [dif_pos hex]
  exact hex.2.2.choose_spec.unique h

/-- Two verifiers with the same sampler and answer-length calculator, whose processors output
the same constraints at index `n`, have the same `n`-th game. -/
theorem tgame_eq_of_lp {S : CL.Sampler ℓ} {L P P' : Decider} {n : ℕ}
    (hP : ∀ x y aR bR cs, LpIs P n x y aR bR cs ↔ LpIs P' n x y aR bR cs) :
    (⟨S, L, P⟩ : TailoredVerifier ℓ).tgame n = (⟨S, L, P'⟩ : TailoredVerifier ℓ).tgame n := by
  have hcons : (⟨S, L, P⟩ : TailoredVerifier ℓ).consOf n =
      (⟨S, L, P'⟩ : TailoredVerifier ℓ).consOf n := by
    funext x y aR bR
    by_cases h : (⟨S, L, P⟩ : TailoredVerifier ℓ).LenDefined n x ∧
        (⟨S, L, P⟩ : TailoredVerifier ℓ).LenDefined n y ∧ ∃ cs, LpIs P n x y aR bR cs
    · obtain ⟨hx, hy, cs, hcs⟩ := h
      rw [consOf_eq_of _ hx hy hcs, consOf_eq_of (V := ⟨S, L, P'⟩) hx hy ((hP _ _ _ _ _).1 hcs)]
    · have h' : ¬((⟨S, L, P'⟩ : TailoredVerifier ℓ).LenDefined n x ∧
          (⟨S, L, P'⟩ : TailoredVerifier ℓ).LenDefined n y ∧ ∃ cs, LpIs P' n x y aR bR cs) :=
        fun ⟨hx, hy, cs, hcs⟩ => h ⟨hx, hy, cs, (hP _ _ _ _ _).2 hcs⟩
      unfold consOf
      rw [dif_neg h, dif_neg h']
      rfl
  unfold tgame
  rw [hcons]
  rfl

/-- **Completeness transfers** between two verifiers with the same sampler and answer-length
calculator whose processors output the same constraints at index `n`. -/
theorem hasPerfectZPC_congr {V W : TailoredVerifier ℓ} {n : ℕ} (hS : V.sampler = W.sampler)
    (hL : V.len = W.len)
    (hP : ∀ x y aR bR cs, LpIs V.lp n x y aR bR cs ↔ LpIs W.lp n x y aR bR cs) :
    V.HasPerfectZPC n ↔ W.HasPerfectZPC n := by
  obtain ⟨S, L, P⟩ := V
  obtain ⟨S', L', P'⟩ := W
  obtain rfl : S = S' := hS
  obtain rfl : L = L' := hL
  unfold HasPerfectZPC
  rw [tgame_eq_of_lp hP]

/-- **The value transfers**, under the same hypotheses. -/
theorem valStar_congr {V W : TailoredVerifier ℓ} {n : ℕ} (hS : V.sampler = W.sampler)
    (hL : V.len = W.len)
    (hP : ∀ x y aR bR cs, LpIs V.lp n x y aR bR cs ↔ LpIs W.lp n x y aR bR cs) :
    V.valStar n = W.valStar n := by
  obtain ⟨S, L, P⟩ := V
  obtain ⟨S', L', P'⟩ := W
  obtain rfl : S = S' := hS
  obtain rfl : L = L' := hL
  unfold valStar
  rw [tgame_eq_of_lp hP]

/-- **A level at which every constraint list holds a rejecting constraint has value `0`.** -/
theorem valStar_eq_zero_of_rejects {n : ℕ}
    (h : ∀ (x y : V.Questions n) (aR bR : BitStr),
      ∃ d, rejectConstraint d ∈ V.consOf n (CL.toBits x) (CL.toBits y) aR bR) :
    V.valStar n = 0 := by
  refine quantumValue_eq_zero_of_reject _ fun x y a b => ?_
  change decide ((V.tgame n).Accepts x y a.1 b.1) = false
  rw [decide_eq_false_iff_not]
  intro hacc
  obtain ⟨d, hd⟩ := h x y (a.1.take ((V.tgame n).lenR x)) (b.1.take ((V.tgame n).lenR y))
  exact not_satisfies_rejectConstraint d (a.1 ++ b.1) (hacc.2.2 _ hd)

end TailoredVerifier

end MIPRE.Tailored

end

/- MIPRE.Tailored.Compression -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Gap-preserving compression of tailored verifiers, as a hypothesis

Paper II of the Aldous–Lyons track (Bowen–Chapman–Vidick, arXiv:2501.00173), Theorem
`thm:compression` (II:1852), proved as `thm:h_level_compression` (II:5643), in the value form
that the paper's Remark II:1876 calls the content of its proofs; the plan is
`planning/aldous-lyons-track.md`, §4.1 and §4.4. The structure `TailoredGapCompression ℓ` is
the data the theorem provides, as `MIPRE.GapCompression` is for the existing pipeline; its
inhabitation is the theorem (Phase 5 of the plan, from the three stage contracts of
`MIPRE.Tailored.Stages`), and the halting reduction is to consume it (Phase 1).

What differs from `MIPRE.GapCompression`:

* the verifiers are tailored, so the output has two components depending on `λ` only — the
  sampler `S^λ` and the answer-length calculator `L^λ` — and the compression procedure computes
  the linear-constraints processor;
* the answer-length calculator never fails on the sampler's questions (`len_total`, the paper's
  "never decodes to `error`", II:1863), which the halting protocol spends once (II:1965, item 3:
  when the machine has halted, the game accepts every well-formatted answer);
* the lengths it outputs are bounded (`len_bound`), in place of `output_rejects_long`: the
  canonical decider rejects every answer of another length;
* completeness is read in perfect Z-aligned permutation strategies commuting along edges
  (`TailoredVerifier.HasPerfectZPC`), not in PCC strategies;
* soundness is the value form, as there: `val*(𝒱_{2^n}) ≤ 1/2` gives `val*(𝒱'_n) ≤ 1/2`. The
  paper states it in entanglement form, `Ent(𝒱'_n, 1/2) ≥ max{Ent(𝒱_{2^n}, 1/2), 2^{2^{λn}-1}}`,
  which needs the anchored parallel repetition theorem and the almost-synchronous rounding; the
  plan's §4.1 records why the value form is taken, and how the halting argument then gets its
  base case from Lin's search branch instead.

The level `ℓ` is a parameter: the fixed point of the halting protocol has input and output at
the same level, that of `S^λ`.
-/

namespace MIPRE.Tailored

open Cost

/-- **Gap-preserving compression of tailored verifiers** (II:1852, value form): the data of a
compression procedure together with the guarantees of the theorem. An instance of this
structure is the theorem. -/
structure TailoredGapCompression (ℓ : ℕ) where
  /-- The universal constant above which the guarantees hold. -/
  C₀ : ℕ
  /-- The compressed sampler `S^λ`, depending only on `λ`. -/
  sampler : ℕ → CL.Sampler ℓ
  /-- Its program, computable from `λ` in time polynomial in the length of `λ`. -/
  samplerProg : PolyTimeFun ℕ Prog
  samplerProg_eq : ∀ lam : ℕ, samplerProg lam = (sampler lam).prog
  /-- The compressed answer-length calculator `L^λ`, depending only on `λ`. -/
  len : ℕ → Decider
  /-- Its program, computable from `λ` in time polynomial in the length of `λ`. -/
  lenProg : PolyTimeFun ℕ Prog
  lenProg_eq : ∀ lam : ℕ, lenProg lam = (len lam).prog
  /-- `Compress`: from the three programs of a tailored verifier and `λ`, the program of the
  compressed linear-constraints processor, in polynomial time. -/
  compress : PolyTimeFun ((Prog × Prog × Prog) × ℕ) Prog
  /-- The output on any input is a tailored verifier with the compressed sampler, the
  compressed answer-length calculator and the compressed linear-constraints processor. -/
  output : Prog × Prog × Prog → ℕ → TailoredVerifier ℓ
  output_sampler : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).sampler = sampler lam
  output_len : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).len = len lam
  output_lp : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).lp.prog = compress (V, lam)
  /-- The polynomial `poly(n, λ)` bounding the running times of the output at index `n`, the
  dimension of the compressed sampler, and the lengths. -/
  bound : Polynomial ℕ
  /-- The degree, in the size of the input, of the running times of the output. -/
  deg : ℕ
  sampler_time : ∀ lam n : ℕ, (sampler lam).TimeBoundAt n (bound.eval (n + lam)) deg
  sampler_dim : ∀ lam n : ℕ, (sampler lam).dim n ≤ bound.eval (n + lam)
  len_time : ∀ lam n : ℕ, (len lam).TimeBoundAt n (bound.eval (n + lam)) deg
  lp_time : ∀ (V : Prog × Prog × Prog) (lam n : ℕ),
    (output V lam).lp.TimeBoundAt n (bound.eval (n + lam)) deg
  /-- The lengths are at most `poly(n, λ)`. -/
  len_bound : ∀ lam n : ℕ, LenBound (len lam) n (bound.eval (n + lam))
  /-- The answer-length calculator halts on every question of the sampler. -/
  len_total : ∀ lam n : ℕ, LenTotal (len lam) n ((sampler lam).dim n)
  /-- **Completeness.** For a `λ`-bounded input and `n ≥ C₀`: a perfect Z-aligned permutation
  strategy commuting along edges for `𝒱_{2^n}` gives one for `𝒱'_n`. -/
  completeness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.HasPerfectZPC (2 ^ n) → (output V.progs lam).HasPerfectZPC n
  /-- **Soundness**, value form. For a `λ`-bounded input and `n ≥ C₀`: `val*(𝒱_{2^n}) ≤ 1/2`
  implies `val*(𝒱'_n) ≤ 1/2`. -/
  soundness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.valStar (2 ^ n) ≤ 1 / 2 → (output V.progs lam).valStar n ≤ 1 / 2

end MIPRE.Tailored

end

/- MIPRE.Foundations.Pipeline.Introspection -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Introspection, as a hypothesis

Blueprint `thm:introspection` (paper `introspection.tex`, `thm:introspection`; ledger nodes
`1.2`, `1.2.3.8`), stated as the data the theorem provides: the structure `Introspection ℓ`.
Its inhabitation is the theorem — the rigidity argument of the paper's Section 8 through the
Pauli basis test `thm:qld` — and nothing here proves it. The composition
`MIPRE.GapCompression.ofPipeline` consumes an instance at `ℓ = 7`.

The reading of the paper's statement in the vocabulary of `MIPRE.Verifier`:

* `ComputeIntroVerifier` takes `(𝒱, λ, ℓ)`; with `ℓ` a parameter of the structure, the
  procedure is a polynomial-time function `compute` of `((S̄, D̄), λ)` returning the program of
  the introspective decider, and the introspective sampler `𝒮^intro_λ` depends only on `λ`
  (paper `lem:intro-sampler-complexity`), with its program computable from `λ`
  (`samplerProg`). On every input, well-formed or not, the output is a `5`-level normal form
  verifier (`output`).
* The ambient complexity clauses hold for every input and every index:
  `TIME_𝒮(n) ≤ (λn + 1)^C`, `TIME_𝒟(n) ≤ 2^{(λn + 1)^C}` and
  `|𝒟^intro| ≤ C(λ+1)^C`. The polynomial exponent is an explicit adaptation of the
  paper's absolute-time bound `2^{Cλn}`: `IsBounded λ` permits input-size degree `λ`,
  which introduces a quadratic exponent in `λ` on legal answers of length `(2^n)^λ`.
  The running times carry the fixed degree `C` in the size of the output verifier's
  input, and the decider rejects every answer longer than its bound (`Budget.B`).
  Answer reduction consumes the same polynomial-exponent budget, and the proved
  compression composition still has polynomial output bounds. The introspective decider keeps `𝒟` within its own
  description only up to `λ` bits (paper `lem:intro-decider-complexity`), which is why the
  size bound does not depend on the input.
* For a `λ`-bounded `ℓ`-level input: a value-`1` PCC strategy for `𝒱_{2^n}` gives
  one for `𝒱^intro_n` (completeness), and `val*(𝒱^intro_n) > 1 - ε` gives
  `val*(𝒱_{2^n}) ≥ 1 - δ(ε, n)` with `δ(ε, n) = a((λn)^a ε^b + (λn)^{-b})` (soundness), the
  constants `a, b` depending on `ℓ` only. Soundness requires `1 ≤ n`, as in the construction's
  indexing convention: the original input is bounded only at `2 ≤ 2^n`. At zero the displayed
  error would vanish and assert an unintended exact conclusion. The paper has `a > 0`; `a ≥ 1` is assumed here,
  which only weakens the clause and is what the proof of `thm:compression` uses.

Answer alphabets follow `MIPRE.GapCompression`: `𝒱_{2^n}` is read with answers of length at
most `(2^n)^λ`, and `𝒱^intro_n` with answers of length at most its time bound, beyond which
its decider rejects.
-/

namespace MIPRE

open Cost

namespace Introspection

/-- The answer bound of the introspective verifier at level `λ` and index `n`: its decider's
running-time coefficient `2^{(λn + 1)^C}`. -/
abbrev ansBound (C lam n : ℕ) : ℕ := 2 ^ ((lam * n + 1) ^ C)

/-- The budget of the introspective verifier at level `λ` and index `n`: sampler within
`(λn + 1)^C`, questions of dimension at most `(λn + 1)^C`, decider within `2^{(λn + 1)^C}`, both
at degree `C`, and no answer longer than `2^{(λn + 1)^C}` accepted. -/
def budget (C lam n : ℕ) : Budget :=
  ⟨(lam * n + 1) ^ C, (lam * n + 1) ^ C, ansBound C lam n, C, ansBound C lam n⟩

/-- The soundness loss `δ(ε, n) = a((λn)^a ε^b + (λn)^{-b})`. -/
noncomputable def delta (a b : ℝ) (lam n : ℕ) (ε : ℝ) : ℝ :=
  a * (((lam : ℝ) * n) ^ a * ε ^ b + ((lam : ℝ) * n) ^ (-b))

/-- At index zero the displayed error vanishes, so soundness cannot use this index. -/
theorem delta_zero_index (a b : ℝ) (lam : ℕ) (ε : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    delta a b lam 0 ε = 0 := by
  simp [delta, Real.zero_rpow ha, Real.zero_rpow (neg_ne_zero.mpr hb)]

/-- Positive introspection indices are exactly the range where the original budget applies. -/
theorem two_le_exp_index_iff (n : ℕ) : 2 ≤ 2 ^ n ↔ 1 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have : n = 0 := by omega
    simp [this] at h
  · intro hn
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hn : 2 ^ 1 ≤ 2 ^ n)

end Introspection

/-- **Introspection** (blueprint `thm:introspection`) for `ℓ`-level inputs: the data of the
procedure `ComputeIntroVerifier` together with the guarantees of the theorem. An instance of
this structure is the theorem. -/
structure Introspection (ℓ : ℕ) where
  /-- The constant `a` of the soundness loss, normalized to `a ≥ 1`. -/
  a : ℝ
  /-- The exponent `b` of the soundness loss, `0 < b ≤ 1`. -/
  b : ℝ
  one_le_a : 1 ≤ a
  b_pos : 0 < b
  b_le_one : b ≤ 1
  /-- The complexity constant `C_intro`. -/
  C : ℕ
  /-- The introspective sampler `𝒮^intro_λ`, depending only on `λ`. -/
  sampler : ℕ → CL.Sampler 5
  /-- Its program, computable from `λ` in polynomial time. -/
  samplerProg : PolyTimeFun ℕ Prog
  samplerProg_eq : ∀ lam : ℕ, samplerProg lam = (sampler lam).prog
  /-- `ComputeIntroVerifier`: from the programs of a verifier and `λ`, the program of the
  introspective decider, in polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog) × ℕ) Prog
  /-- The output on any input is a `5`-level normal form verifier, with the introspective
  sampler and the introspective decider. -/
  output : Prog × Prog → ℕ → Verifier 5
  output_sampler : ∀ (V : Prog × Prog) (lam : ℕ), (output V lam).sampler = sampler lam
  output_decider : ∀ (V : Prog × Prog) (lam : ℕ), (output V lam).decider.prog = compute (V, lam)
  /-- The complexity clauses, for every input and index. -/
  within : ∀ (V : Prog × Prog) (lam n : ℕ), (output V lam).Within n (Introspection.budget C lam n)
  /-- `|𝒟^intro| ≤ C λ^C`, for every input. -/
  decider_size : ∀ (V : Prog × Prog) (lam : ℕ), (output V lam).decider.size ≤ C * (lam + 1) ^ C
  /-- **Completeness.** For a `λ`-bounded input: a value-`1` PCC strategy for `𝒱_{2^n}` gives
  one for `𝒱^intro_n`. -/
  completeness : ∀ (V : Verifier ℓ) (lam n : ℕ), V.IsBounded lam →
    V.HasPerfectPCC (2 ^ n) ((2 ^ n) ^ lam) →
    (output (V.sampler.prog, V.decider.prog) lam).HasPerfectPCC n (Introspection.ansBound C lam n)
  /-- **Soundness.** For a `λ`-bounded input and `n ≥ 1`: `val*(𝒱^intro_n) > 1 - ε` gives
  `val*(𝒱_{2^n}) ≥ 1 - δ(ε, n)`. -/
  soundness : ∀ (V : Verifier ℓ) (lam n : ℕ) (ε : ℝ), V.IsBounded lam → 1 ≤ n → 0 < ε →
    1 - ε < (output (V.sampler.prog, V.decider.prog) lam).valStar n (Introspection.ansBound C lam n) →
    1 - Introspection.delta a b lam n ε ≤ V.valStar (2 ^ n) ((2 ^ n) ^ lam)

/-- **The soundness clause of introspection in a value model**: the field `soundness` with the
value `val*` replaced by the model's. The field is the tensor-product case
(`Introspection.soundIn_tensor`); for the compiler of the main theorem, the commuting-operator case
follows from the soundness of the Pauli basis test in the commuting-operator model
(`Introspection.seven_soundIn_commuting`, Phase 4 of `planning/mipco-track.md`). -/
def Introspection.SoundIn {ℓ : ℕ} (I : Introspection ℓ) (ω : ValueModel) : Prop :=
  ∀ (V : Verifier ℓ) (lam n : ℕ) (ε : ℝ), V.IsBounded lam → 1 ≤ n → 0 < ε →
    1 - ε < (I.output (V.sampler.prog, V.decider.prog) lam).val ω n
      (Introspection.ansBound I.C lam n) →
    1 - Introspection.delta I.a I.b lam n ε ≤ V.val ω (2 ^ n) ((2 ^ n) ^ lam)

/-- The soundness clause of introspection is soundness in the tensor-product model. -/
theorem Introspection.soundIn_tensor {ℓ : ℕ} (I : Introspection ℓ) : I.SoundIn .tensor :=
  I.soundness

end MIPRE

end

/- MIPRE.Foundations.Pipeline.AnswerReduction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Answer reduction, as a hypothesis

Blueprint `thm:answer-reduction` (paper `ld_compiler.tex`, `thm:ar`; ledger nodes `1.3`,
`1.3.4`), stated as the data the theorem provides: the structure `AnswerReduction ℓ`. Its
inhabitation is the theorem — oracularization (`MIPRE.Oracularization`) composed with the
bespoke PCP for deciders (`thm:pcp-decider`) — and nothing here proves it. The composition
`MIPRE.GapCompression.ofPipeline` consumes an instance at `ℓ = 5`, the level of the
introspective verifier, and reads its output at `max (5 + 2) 5 = 7` levels.

The reading of the paper's statement in the vocabulary of `MIPRE.Verifier`:

* `ComputeAnsVerifier` takes `(𝒱, λ, μ, σ)` (and `ℓ`, here a parameter of the structure). The
  answer-reduced sampler depends only on the input sampler and the parameters (`sampler`),
  with its program computable in polynomial time (`samplerProg`); the decider is computed
  from the input programs and the parameters (`compute`).
* The ambient input budget `inBudget λ μ n` bounds the sampler and dimension by
  `(λn + 1)^μ`, and the decider and answer length by `2^{(λn + 1)^μ}`, together with
  `𝒟.size ≤ σ`; the complexity clause asks `𝒮.size ≤ σ` as well (below). This explicitly
  adapts the paper's absolute-time hypothesis `TIME_𝒟(n) ≤ (2^{λn})^μ` to the ambient
  input-size degree: the logarithm of the permitted absolute decider time on legal inputs is
  polynomial in the sampler's budget when `λ, n ≥ 1`.
  The ambient sampler also has input-size degree `μ`: on inputs of size `O(L)`, where
  `L = (λn + 1)^μ`, its cost can be `L * O(L)^μ`. A universal polynomial in `L + σ` alone
  does not bound that uniformly in `μ`. We therefore use the explicit ambient output bound
  `outBound bound λ μ σ n = (bound.eval (L + σ + λ + n))^(μ + 1)`, at degree
  `outDegree deg μ = deg * (μ + 1)`, and reject longer answers. This is a conservative
  adaptation of the paper's absolute-time contract, not a proof of that adaptation or of
  answer reduction. Compression fixes `μ`, so its final bound remains polynomial.
* The complexity clause bounds the input sampler's description by `σ` too. The output
  simulates the input sampler (the oracularized sampler and the answer-reduced decider both
  call it through the universal machine), and the simulation's overhead is polynomial in the
  size of the program simulated as well as in its running time; the paper's `thm:ar` bounds
  only `|𝒟|`, and its `poly((λn)^μ, σ)` running times hold for a sampler of bounded size, as
  the introspective sampler that compression feeds it is. Completeness and soundness do not
  need the bound and keep the paper's hypothesis.
* For `n ≥ C_ar` (the paper's threshold): a value-`1` PCC strategy for `𝒱_n` gives one for
  `𝒱^ans_n` (completeness), and `val*(𝒱^ans_n) > 1 - ε` gives `val*(𝒱_n) ≥ 1 - δ(ε, n)` with
  `δ(ε, n) = σ^a((λn)^{μa} ε^b + (λn)^{-μb})` (soundness), for universal constants `a, b`, with
  `a ≥ 1` assumed as in `Introspection`. The blueprint's statement has no threshold; the
  paper's does, and it is kept. Completeness also asks `λ, μ ≥ 1`, as soundness asks `λ ≥ 1`:
  the paper's regime, in which `(λn + 1)^μ ≥ n + 1`. The PCP's validity hypotheses bound
  `2 log n` by its time bound, which grows with `(λn + 1)^μ` only; at `λ = 0` or `μ = 0` that is
  a constant and fails for large `n`, so the clause would be false there. Compression's `λ` is at
  least `2` and its `μ` at least `1`.

Answer alphabets: `𝒱_n` is read with answers of length at most the decider's time bound
`2^{(λn + 1)^μ}`, the length the PCP decodes to, and `𝒱^ans_n`
with answers of length at most its own time bound, beyond which its decider rejects.
-/

namespace MIPRE

open Cost

namespace AnswerReduction

/-- The answer bound answer reduction reads its input at: the decider's time bound
`2^{(λn + 1)^μ}`. -/
abbrev inAns (lam mu n : ℕ) : ℕ := 2 ^ ((lam * n + 1) ^ mu)

/-- The budget answer reduction asks of its input at index `n`: sampler within `(λn + 1)^μ`,
questions of dimension at most `(λn + 1)^μ`, decider within `2^{(λn + 1)^μ}`, at degree `μ`,
and no answer longer than `2^{(λn + 1)^μ}` accepted. -/
def inBudget (lam mu n : ℕ) : Budget :=
  ⟨(lam * n + 1) ^ mu, (lam * n + 1) ^ mu, inAns lam mu n, mu, inAns lam mu n⟩

/-- The argument of the polynomial bounding the output at index `n`: `(λn + 1)^μ + σ + λ + n`.
For `λ, μ ≥ 1` and `n ≥ 2`, the paper's regime, `λ + n ≤ 2 (λn)^μ` and the last two terms change
nothing; they are there for the indices where `(λn + 1)^μ` does not grow with `n` — `λ = 0`,
`μ = 0`, or `n = 0` — at which the output still computes the PCP's parameters from `n` and `λ`. -/
abbrev arg (lam mu sigma n : ℕ) : ℕ := (lam * n + 1) ^ mu + sigma + lam + n

/-- The ambient output bound, retaining the input sampler's degree `μ`. For fixed `μ`,
this is a polynomial in the base argument. -/
abbrev outBound (bound : Polynomial ℕ) (lam mu sigma n : ℕ) : ℕ :=
  (bound.eval (arg lam mu sigma n)) ^ (mu + 1)

/-- The output's input-size degree after simulating a degree-`μ` input sampler. -/
abbrev outDegree (deg mu : ℕ) : ℕ := deg * (mu + 1)

/-- A sampler with coefficient `L` and degree `μ`, called on an input of encoded size
at most `B - 1`, costs at most `B^(μ + 1)` when `L ≤ B`. This is the arithmetic reason
for the extra power in `outBound`; supplying the actual compiler calls remains part of
constructing an `AnswerReduction`. -/
theorem sampler_cost_le_power {L B s mu : ℕ} (hL : L ≤ B) (hs : s + 1 ≤ B) :
    L * (s + 1) ^ mu ≤ B ^ (mu + 1) := by
  calc L * (s + 1) ^ mu ≤ B * B ^ mu :=
      Nat.mul_le_mul hL (Nat.pow_le_pow_left hs mu)
    _ = B ^ (mu + 1) := by rw [pow_succ, Nat.mul_comm]

/-- The soundness loss `δ(ε, n) = σ^a((λn)^{μa} ε^b + (λn)^{-μb})`. -/
noncomputable def delta (a b : ℝ) (lam mu sigma n : ℕ) (ε : ℝ) : ℝ :=
  (sigma : ℝ) ^ a *
    (((lam : ℝ) * n) ^ ((mu : ℝ) * a) * ε ^ b + ((lam : ℝ) * n) ^ (-((mu : ℝ) * b)))

end AnswerReduction

/-- **Answer reduction** (blueprint `thm:answer-reduction`) for `ℓ`-level inputs: the data of
the procedure `ComputeAnsVerifier` together with the guarantees of the theorem. An instance of
this structure is the theorem. -/
structure AnswerReduction (ℓ : ℕ) where
  /-- The constant `a` of the soundness loss, normalized to `a ≥ 1`. -/
  a : ℝ
  /-- The exponent `b` of the soundness loss, `0 < b ≤ 1`. -/
  b : ℝ
  one_le_a : 1 ≤ a
  b_pos : 0 < b
  b_le_one : b ≤ 1
  /-- The threshold `C_ar` above which the completeness and soundness clauses hold. -/
  C : ℕ
  /-- The universal base polynomial for the ambient output bound `outBound`. -/
  bound : Polynomial ℕ
  /-- The universal base degree; the output's input-size degree is `outDegree deg μ`. -/
  deg : ℕ
  /-- The answer-reduced sampler, a function of the input sampler and `(λ, μ, σ)`. -/
  sampler : CL.Sampler ℓ → ℕ → ℕ → ℕ → CL.Sampler (max (ℓ + 2) 5)
  /-- Its program, computable from the input sampler's program and the parameters in
  polynomial time. -/
  samplerProg : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog
  samplerProg_eq : ∀ (S : CL.Sampler ℓ) (lam mu sigma : ℕ),
    samplerProg (S.prog, lam, mu, sigma) = (sampler S lam mu sigma).prog
  /-- `ComputeAnsVerifier`: the answer-reduced decider, from the input programs and
  `(λ, μ, σ)`, in polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog) × ℕ × ℕ × ℕ) Prog
  /-- The output on a normal form input, at parameters `(λ, μ, σ)`: a `max (ℓ + 2) 5`-level
  normal form verifier. -/
  output : Verifier ℓ → ℕ → ℕ → ℕ → Verifier (max (ℓ + 2) 5)
  output_sampler : ∀ (V : Verifier ℓ) (lam mu sigma : ℕ),
    (output V lam mu sigma).sampler = sampler V.sampler lam mu sigma
  output_decider : ∀ (V : Verifier ℓ) (lam mu sigma : ℕ),
    (output V lam mu sigma).decider.prog =
      compute ((V.sampler.prog, V.decider.prog), lam, mu, sigma)
  /-- The complexity clause: an input within `inBudget λ μ n` with `|𝒮|, |𝒟| ≤ σ` gives an
  output within `outBound bound λ μ σ n` at degree `outDegree deg μ`, rejecting longer
  answers. -/
  within : ∀ (V : Verifier ℓ) (lam mu sigma n : ℕ),
    V.Within n (AnswerReduction.inBudget lam mu n) → V.size ≤ sigma →
    (output V lam mu sigma).Within n
      (Budget.uniform (AnswerReduction.outBound bound lam mu sigma n)
        (AnswerReduction.outDegree deg mu))
  /-- **Completeness**, for `n ≥ C_ar` and `λ, μ ≥ 1`. -/
  completeness : ∀ (V : Verifier ℓ) (lam mu sigma n : ℕ), C ≤ n → 1 ≤ lam → 1 ≤ mu →
    V.Within n (AnswerReduction.inBudget lam mu n) → V.decider.size ≤ sigma →
    V.HasPerfectPCC n (AnswerReduction.inAns lam mu n) →
    (output V lam mu sigma).HasPerfectPCC n (AnswerReduction.outBound bound lam mu sigma n)
  /-- **Soundness**, for `n ≥ max C_ar 2` and `λ ≥ 1`: `val*(𝒱^ans_n) > 1 - ε` gives
  `val*(𝒱_n) ≥ 1 - δ(ε, n)`. -/
  soundness : ∀ (V : Verifier ℓ) (lam mu sigma n : ℕ) (ε : ℝ), C ≤ n → 2 ≤ n → 1 ≤ lam →
    V.Within n (AnswerReduction.inBudget lam mu n) → V.decider.size ≤ sigma → 0 < ε →
    1 - ε < (output V lam mu sigma).valStar n (AnswerReduction.outBound bound lam mu sigma n) →
    1 - AnswerReduction.delta a b lam mu sigma n ε ≤ V.valStar n (AnswerReduction.inAns lam mu n)

/-- **The soundness clause of answer reduction in a value model**: the field `soundness` with
the value `val*` replaced by the model's. The field is the tensor-product case
(`AnswerReduction.soundIn_tensor`); the commuting-operator case is what Phase 3 of
`planning/mipco-track.md` proves. -/
def AnswerReduction.SoundIn {ℓ : ℕ} (A : AnswerReduction ℓ) (ω : ValueModel) : Prop :=
  ∀ (V : Verifier ℓ) (lam mu sigma n : ℕ) (ε : ℝ), A.C ≤ n → 2 ≤ n → 1 ≤ lam →
    V.Within n (AnswerReduction.inBudget lam mu n) → V.decider.size ≤ sigma → 0 < ε →
    1 - ε < (A.output V lam mu sigma).val ω n (AnswerReduction.outBound A.bound lam mu sigma n) →
    1 - AnswerReduction.delta A.a A.b lam mu sigma n ε ≤ V.val ω n (AnswerReduction.inAns lam mu n)

/-- The soundness clause of answer reduction is soundness in the tensor-product model. -/
theorem AnswerReduction.soundIn_tensor {ℓ : ℕ} (A : AnswerReduction ℓ) : A.SoundIn .tensor :=
  A.soundness

end MIPRE

end

/- MIPRE.Foundations.Pipeline.Repetition -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Parallel repetition of normal form verifiers, as a hypothesis

Blueprint `thm:parallel-repetition` (paper `parallel_amplification.tex`, `thm:repetition`, in
its direct rather than anchored form; ledger nodes `1.4`, `1.4.3`, `1.4.3.1`), stated as the
data the theorem provides: the structure `Repetition ℓ`. Its inhabitation is the theorem: the
game-level direct repetition theorem `thm:direct-repetition-q`
(`MIPRE.Repetition.quantumValue_repeat_le`, vendored) packaged at the level of verifiers — a
sampler running `k(n)` independent copies of the input sampler, a decider parsing a
self-delimiting `k(n)`-tuple of answers and running the input decider on every coordinate.
Nothing here proves it. The composition `MIPRE.GapCompression.ofPipeline` consumes an
instance at `ℓ = 7`.

The reading of the paper's statement in the vocabulary of `MIPRE.Verifier`:

* `ComputeParrepVerifier` takes `(𝒱, ℓ, λ, τ)`; the number of repetitions is
  `k(n) = (λn)^τ`, read as `2^{τ(|λ| + |n|)}` with `|·|` the bit length — the power of two just
  above `(λn)^τ` (`Nat.size`), which a program of the ambient model writes down by a walk over
  the bits of `λ` and `n`, where the paper's expression would need multiplication. The repeated
  decider parses each coordinate of an answer against a length `2^{β(|λ| + |n|)}` — the paper's
  `B_𝒟(n)`, read from the timeout-counter form of the decider there, and a further parameter
  `β` here — so the procedure is a polynomial-time function of the input programs and
  `(λ, τ, β)` (`compute`); the repeated sampler depends only on the input sampler and `(λ, τ)`
  (`sampler`).
* The complexity clause bounds the output at index `n` by a polynomial in `k(n)`, the parse
  length, the input's budget at `n`, the input's description length, the raw parameters and the
  input's cost on the dimension query (`Repetition.arg`; the paper's
  `poly(k(n), TIME_𝒮(n))` and `poly(k(n), B_𝒟(n))`), at a degree affine in the input's — the
  repeated decider runs the input decider through the universal machine, whose overhead is
  polynomial — and the answers it accepts by a polynomial in `k(n)` and the parse length alone.
* Completeness: a value-`1` PCC strategy for `𝒱_n` gives one for `𝒱^rep_n`.
* Soundness: `val*(𝒱_n) ≤ 1 - ε` gives `val*(𝒱^rep_n) ≤ exp(-c ε^13 k(n) / (B + 1))`, with
  `B = 2^{β(|λ| + |n|)}` the parse length: `thm:direct-repetition-q` with `log(|𝒜||ℬ|) ≤ 2(B + 1)`
  for answer alphabets of strings of length at most `B`, the constant `c` absorbing the
  factor `3`. The exponent `13` is the vendored theorem's.

Answer alphabets: `𝒱_n` is read with answers of length at most the parse length, so that the
repeated game is exactly the direct repetition of `𝒱_n` at that alphabet, and `𝒱^rep_n` with
answers of length at most its own bound, beyond which its decider rejects.
-/

namespace MIPRE

open Cost

namespace Repetition

/-- The number of repetitions `k(n) = 2^{τ(|λ| + |n|)}`, at least `(λn + 1)^τ`. -/
abbrev reps (lam tau n : ℕ) : ℕ := 2 ^ (tau * (Nat.size lam + Nat.size n))

/-- The length against which each coordinate of an answer is parsed: `2^{β(|λ| + |n|)}`, at
least `(λn + 1)^β` and at most `(λn + 1)^{6β}` for `λ, n ≥ 1`. -/
abbrev parseBound (lam beta n : ℕ) : ℕ := 2 ^ (beta * (Nat.size lam + Nat.size n))

/-- The argument of the polynomial bounding the running times of the output at index `n`: the
repetition count, the parse length, the input's budget and description length, the raw
parameters `λ, τ, β, n` (the paper's `poly(k(n), TIME_𝒮(n))` dominates them when `τ ≥ 1`; here
they are added, since `τ = 0` is allowed), and `10^{R.k}`, the input's time on the dimension
query — an input of fixed size `9`, which the output asks on every input of its own,
including the empty one, and whose cost at degree `R.k` no polynomial in the other quantities
dominates. -/
abbrev arg (lam tau beta n : ℕ) (R : Budget) (s : ℕ) : ℕ :=
  reps lam tau n + parseBound lam beta n + R.S + R.d + R.D + R.B + s + lam + tau + beta + n +
    10 ^ R.k

/-- The argument of the polynomial bounding the answers of the output at index `n`. -/
abbrev ansArg (lam tau beta n : ℕ) : ℕ := reps lam tau n + parseBound lam beta n

/-- The soundness bound `exp(-c ε^13 k / (B + 1))`. -/
noncomputable def soundBound (c ε : ℝ) (k B : ℕ) : ℝ :=
  Real.exp (-(c * ε ^ 13 * (k : ℝ) / ((B : ℝ) + 1)))

/-- The soundness bound is antitone in the constant. -/
theorem soundBound_anti {c c' ε : ℝ} (hc : c ≤ c') (hε : 0 ≤ ε) (k B : ℕ) :
    soundBound c' ε k B ≤ soundBound c ε k B := by
  unfold soundBound
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  refine div_le_div_of_nonneg_right ?_ hB.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hε _))
    (Nat.cast_nonneg _)

end Repetition

/-- **Parallel repetition of normal form verifiers** (blueprint `thm:parallel-repetition`) for
`ℓ`-level inputs: the data of the procedure `ComputeParrepVerifier` together with the
guarantees of the theorem. An instance of this structure is the theorem. -/
structure Repetition (ℓ : ℕ) where
  /-- The constant of the soundness exponent. -/
  c : ℝ
  c_pos : 0 < c
  /-- The polynomial bounding the running times and dimension of the output. -/
  bound : Polynomial ℕ
  /-- The polynomial bounding the length of the answers the output accepts, in `k(n)` and the
  parse length. -/
  ansBound : Polynomial ℕ
  /-- The degree multiplier of the output's running times. -/
  deg : ℕ
  /-- The repeated sampler, a function of the input sampler and `(λ, τ)`. -/
  sampler : CL.Sampler ℓ → ℕ → ℕ → CL.Sampler ℓ
  /-- Its program, computable from the input sampler's program and `(λ, τ)` in polynomial
  time. -/
  samplerProg : PolyTimeFun (Prog × ℕ × ℕ) Prog
  samplerProg_eq : ∀ (S : CL.Sampler ℓ) (lam tau : ℕ),
    samplerProg (S.prog, lam, tau) = (sampler S lam tau).prog
  /-- `ComputeParrepVerifier`: the repeated decider, from the input programs and `(λ, τ, β)`,
  in polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog) × ℕ × ℕ × ℕ) Prog
  /-- The output on a normal form input, at parameters `(λ, τ, β)`. -/
  output : Verifier ℓ → ℕ → ℕ → ℕ → Verifier ℓ
  output_sampler : ∀ (V : Verifier ℓ) (lam tau beta : ℕ),
    (output V lam tau beta).sampler = sampler V.sampler lam tau
  output_decider : ∀ (V : Verifier ℓ) (lam tau beta : ℕ),
    (output V lam tau beta).decider.prog =
      compute ((V.sampler.prog, V.decider.prog), lam, tau, beta)
  /-- The complexity clause: within a polynomial of `k(n)`, the parse length, the input's
  budget and the input's description length, at degree `deg (k + 1)`, and answers within a
  polynomial of `k(n)` and the parse length. -/
  within : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (R : Budget), V.Within n R →
    (output V lam tau beta).Within n
      ⟨bound.eval (Repetition.arg lam tau beta n R V.size),
        bound.eval (Repetition.arg lam tau beta n R V.size),
        bound.eval (Repetition.arg lam tau beta n R V.size), deg * (R.k + 1),
        ansBound.eval (Repetition.ansArg lam tau beta n)⟩
  /-- **Completeness.** -/
  completeness : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ),
    V.HasPerfectPCC n (Repetition.parseBound lam beta n) →
    (output V lam tau beta).HasPerfectPCC n (ansBound.eval (Repetition.ansArg lam tau beta n))
  /-- **Soundness.** `val*(𝒱_n) ≤ 1 - ε` gives `val*(𝒱^rep_n) ≤ exp(-c ε^13 k(n) / (B + 1))`. -/
  soundness : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    V.valStar n (Repetition.parseBound lam beta n) ≤ 1 - ε →
    (output V lam tau beta).valStar n (ansBound.eval (Repetition.ansArg lam tau beta n)) ≤
      Repetition.soundBound c ε (Repetition.reps lam tau n) (Repetition.parseBound lam beta n)

/-- **The soundness clause of parallel repetition in a value model**: the field `soundness` with
the value `val*` replaced by the model's. The field is the tensor-product case
(`Repetition.soundIn_tensor`); the commuting-operator case is what Phase 2 of
`planning/mipco-track.md` proves, from the vendored `commutingOperatorValue_repeat_le`. -/
def Repetition.SoundIn {ℓ : ℕ} (R : Repetition ℓ) (ω : ValueModel) : Prop :=
  ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    V.val ω n (Repetition.parseBound lam beta n) ≤ 1 - ε →
    (R.output V lam tau beta).val ω n (R.ansBound.eval (Repetition.ansArg lam tau beta n)) ≤
      Repetition.soundBound R.c ε (Repetition.reps lam tau n) (Repetition.parseBound lam beta n)

/-- The soundness clause of parallel repetition is soundness in the tensor-product model. -/
theorem Repetition.soundIn_tensor {ℓ : ℕ} (R : Repetition ℓ) : R.SoundIn .tensor :=
  R.soundness

/-- **The same procedure with a smaller soundness constant.** Every clause survives: soundness
because the bound is antitone in the constant (`Repetition.soundBound_anti`). This is how one
procedure serves two value models whose repetition theorems have different constants: the
exponent `τ` of the compression is chosen against the smaller one. -/
def Repetition.withConst {ℓ : ℕ} (R : Repetition ℓ) (c : ℝ) (hc : 0 < c) (hle : c ≤ R.c) :
    Repetition ℓ :=
  { R with
    c := c
    c_pos := hc
    soundness := fun V lam tau beta n ε hε hε1 h =>
      (R.soundness V lam tau beta n ε hε hε1 h).trans (Repetition.soundBound_anti hle hε.le _ _) }

/-- Lowering the constant keeps soundness in every value model. -/
theorem Repetition.SoundIn.withConst {ℓ : ℕ} {R : Repetition ℓ} {ω : ValueModel}
    (h : R.SoundIn ω) (c : ℝ) (hc : 0 < c) (hle : c ≤ R.c) : (R.withConst c hc hle).SoundIn ω :=
  fun V lam tau beta n ε hε hε1 hV =>
    (h V lam tau beta n ε hε hε1 hV).trans (Repetition.soundBound_anti hle hε.le _ _)

end MIPRE

end

/- MIPRE.Tailored.Stages -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The three stages of tailored compression, as hypotheses

Paper II of the Aldous–Lyons track (Bowen–Chapman–Vidick, arXiv:2501.00173): question reduction
(`thm:h_level_question_reduciton`, II:5712), answer reduction (`thm:main_ans_red`, II:6883) and
parallel repetition (`thm:repetition`, II:11103), each in value form; the plan is
`planning/aldous-lyons-track.md`, §4 and §5. Each structure is the data its theorem provides,
in the vocabulary of `MIPRE.Introspection`, `MIPRE.AnswerReduction` and `MIPRE.Repetition` —
the same parameters, budgets and soundness losses — with tailored verifiers in and out:

* the output's answer-length calculator is part of the data, as a function of the parameters
  (the paper's `A^λ_qr` and `A_ar` depend on `λ` only, II:5712 and II:6883) or, for repetition,
  of the input's sampler and answer-length calculator;
* the answer-length calculators halt on the sampler's questions (`len_total`), and the budgets
  bound the lengths (`TailoredVerifier.Within`);
* completeness is read in perfect Z-aligned permutation strategies commuting along edges;
* the answer bounds of the existing contracts disappear: a tailored game reads every answer at
  its own length. Repetition keeps one, the bound `B` on the input's lengths, which its
  soundness loss depends on; its parse parameter `β` disappears with it, as the repeated
  linear-constraints processor reads the coordinates' lengths from the input's calculator
  (II:11464–11516).

These are the Phase 0 contracts, written before any construction; the stages that inhabit
them (Phases 2–4) may revise them, as the existing contracts were revised when theirs were
built. `TailoredGapCompression.ofTailoredPipeline`, their composition, is Phase 5.
-/

namespace MIPRE.Tailored

open Cost

/-- **Question reduction** (II:5712) for `ℓ`-level tailored inputs, in value form. On the
plan's Route A its inhabitant is a tailored presentation of the repository's introspection
verifier (`MIPRE.Introspection.seven`), applied to the input padded to constant lengths
(II:6219): the same sampler, an answer-length calculator reading the question's type, and a
linear-constraints processor whose constraints accept exactly what the introspective decider
accepts. -/
structure TailoredIntrospection (ℓ : ℕ) where
  /-- The constant `a` of the soundness loss, normalized to `a ≥ 1`. -/
  a : ℝ
  /-- The exponent `b` of the soundness loss, `0 < b ≤ 1`. -/
  b : ℝ
  one_le_a : 1 ≤ a
  b_pos : 0 < b
  b_le_one : b ≤ 1
  /-- The complexity constant. -/
  C : ℕ
  /-- The introspective sampler, depending only on `λ`. -/
  sampler : ℕ → CL.Sampler 5
  samplerProg : PolyTimeFun ℕ Prog
  samplerProg_eq : ∀ lam : ℕ, samplerProg lam = (sampler lam).prog
  /-- The introspective answer-length calculator, depending only on `λ`. -/
  len : ℕ → Decider
  lenProg : PolyTimeFun ℕ Prog
  lenProg_eq : ∀ lam : ℕ, lenProg lam = (len lam).prog
  /-- The introspective linear-constraints processor, from the input programs and `λ`, in
  polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog × Prog) × ℕ) Prog
  output : Prog × Prog × Prog → ℕ → TailoredVerifier 5
  output_sampler : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).sampler = sampler lam
  output_len : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).len = len lam
  output_lp : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).lp.prog = compute (V, lam)
  /-- The complexity clauses, for every input and index. -/
  within : ∀ (V : Prog × Prog × Prog) (lam n : ℕ),
    (output V lam).Within n (Introspection.budget C lam n)
  /-- `|LP^intro| ≤ C λ^C`, for every input. -/
  lp_size : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).lp.size ≤ C * (lam + 1) ^ C
  len_total : ∀ lam n : ℕ, LenTotal (len lam) n ((sampler lam).dim n)
  /-- **Completeness.** For a `λ`-bounded input. -/
  completeness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ), V.IsBounded lam →
    V.HasPerfectZPC (2 ^ n) → (output V.progs lam).HasPerfectZPC n
  /-- **Soundness.** For a `λ`-bounded input and `n ≥ 1`: `val*(𝒱^intro_n) > 1 - ε` gives
  `val*(𝒱_{2^n}) ≥ 1 - δ(ε, n)`. -/
  soundness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ) (ε : ℝ), V.IsBounded lam → 1 ≤ n →
    0 < ε → 1 - ε < (output V.progs lam).valStar n →
    1 - Introspection.delta a b lam n ε ≤ V.valStar (2 ^ n)

/-- **Answer reduction** (II:6883) for `ℓ`-level tailored inputs, in value form: the paper's
tailored PCP (purification, oracularization, triangulation, decoupling, the output indicator
and its decoupled Cook–Levin description, the low-degree test), with the parameters
`(λ, μ, σ)` and the budgets of `MIPRE.AnswerReduction`. -/
structure TailoredAnswerReduction (ℓ : ℕ) where
  /-- The constant `a` of the soundness loss, normalized to `a ≥ 1`. -/
  a : ℝ
  /-- The exponent `b` of the soundness loss, `0 < b ≤ 1`. -/
  b : ℝ
  one_le_a : 1 ≤ a
  b_pos : 0 < b
  b_le_one : b ≤ 1
  /-- The threshold above which the completeness and soundness clauses hold. -/
  C : ℕ
  /-- The base polynomial of the output bound `AnswerReduction.outBound`. -/
  bound : Polynomial ℕ
  /-- The base degree; the output's degree is `AnswerReduction.outDegree deg μ`. -/
  deg : ℕ
  /-- The answer-reduced sampler, a function of the input sampler and `(λ, μ, σ)`. -/
  sampler : CL.Sampler ℓ → ℕ → ℕ → ℕ → CL.Sampler (max (ℓ + 2) 5)
  samplerProg : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog
  samplerProg_eq : ∀ (S : CL.Sampler ℓ) (lam mu sigma : ℕ),
    samplerProg (S.prog, lam, mu, sigma) = (sampler S lam mu sigma).prog
  /-- The answer-reduced answer-length calculator, depending only on `(λ, μ, σ)`. -/
  len : ℕ → ℕ → ℕ → Decider
  lenProg : PolyTimeFun (ℕ × ℕ × ℕ) Prog
  lenProg_eq : ∀ lam mu sigma : ℕ, lenProg (lam, mu, sigma) = (len lam mu sigma).prog
  /-- The answer-reduced linear-constraints processor, from the input programs and
  `(λ, μ, σ)`, in polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog × Prog) × ℕ × ℕ × ℕ) Prog
  output : TailoredVerifier ℓ → ℕ → ℕ → ℕ → TailoredVerifier (max (ℓ + 2) 5)
  output_sampler : ∀ (V : TailoredVerifier ℓ) (lam mu sigma : ℕ),
    (output V lam mu sigma).sampler = sampler V.sampler lam mu sigma
  output_len : ∀ (V : TailoredVerifier ℓ) (lam mu sigma : ℕ),
    (output V lam mu sigma).len = len lam mu sigma
  output_lp : ∀ (V : TailoredVerifier ℓ) (lam mu sigma : ℕ),
    (output V lam mu sigma).lp.prog = compute (V.progs, lam, mu, sigma)
  /-- The complexity clause, as `MIPRE.AnswerReduction.within`. -/
  within : ∀ (V : TailoredVerifier ℓ) (lam mu sigma n : ℕ),
    V.Within n (AnswerReduction.inBudget lam mu n) → V.size ≤ sigma →
    (output V lam mu sigma).Within n
      (Budget.uniform (AnswerReduction.outBound bound lam mu sigma n)
        (AnswerReduction.outDegree deg mu))
  len_total : ∀ (V : TailoredVerifier ℓ) (lam mu sigma n : ℕ),
    LenTotal (len lam mu sigma) n ((sampler V.sampler lam mu sigma).dim n)
  /-- **Completeness**, for `n ≥ C` and `λ, μ ≥ 1`. -/
  completeness : ∀ (V : TailoredVerifier ℓ) (lam mu sigma n : ℕ), C ≤ n → 1 ≤ lam → 1 ≤ mu →
    V.Within n (AnswerReduction.inBudget lam mu n) → V.size ≤ sigma →
    V.HasPerfectZPC n → (output V lam mu sigma).HasPerfectZPC n
  /-- **Soundness**, for `n ≥ max C 2` and `λ ≥ 1`: `val*(𝒱^ans_n) > 1 - ε` gives
  `val*(𝒱_n) ≥ 1 - δ(ε, n)`. -/
  soundness : ∀ (V : TailoredVerifier ℓ) (lam mu sigma n : ℕ) (ε : ℝ), C ≤ n → 2 ≤ n →
    1 ≤ lam → V.Within n (AnswerReduction.inBudget lam mu n) → V.size ≤ sigma → 0 < ε →
    1 - ε < (output V lam mu sigma).valStar n →
    1 - AnswerReduction.delta a b lam mu sigma n ε ≤ V.valStar n

namespace TailoredRepetition

/-- The argument of the polynomial bounding the repeated verifier at index `n`: the
repetition count, the input's budget and description length, the parameters, and `10^{R.k}`,
the input's cost on the dimension query (as in `MIPRE.Repetition.arg`, without the parse
length, which a tailored verifier does not need). -/
abbrev arg (lam tau n : ℕ) (R : Budget) (s : ℕ) : ℕ :=
  Repetition.reps lam tau n + R.S + R.d + R.D + R.B + s + lam + tau + n + 10 ^ R.k

end TailoredRepetition

/-- **Parallel repetition** (II:11103) of `ℓ`-level tailored verifiers, in value form and
direct rather than anchored: `k(n) = Repetition.reps λ τ n` independent copies, the lengths
added coordinate by coordinate, the constraints of each coordinate padded with zeros to the
whole answer (II:11464–11516), and the soundness of the vendored direct repetition theorem
(`MIPRE.Repetition.quantumValue_repeat_le`). The paper's anchored, entanglement-preserving
form is not needed on the plan's route (§4.1). -/
structure TailoredRepetition (ℓ : ℕ) where
  /-- The constant of the soundness exponent. -/
  c : ℝ
  c_pos : 0 < c
  /-- The polynomial bounding the running times and dimension of the output. -/
  bound : Polynomial ℕ
  /-- The degree multiplier of the output's running times. -/
  deg : ℕ
  /-- The repeated sampler, a function of the input sampler and `(λ, τ)`. -/
  sampler : CL.Sampler ℓ → ℕ → ℕ → CL.Sampler ℓ
  samplerProg : PolyTimeFun (Prog × ℕ × ℕ) Prog
  samplerProg_eq : ∀ (S : CL.Sampler ℓ) (lam tau : ℕ),
    samplerProg (S.prog, lam, tau) = (sampler S lam tau).prog
  /-- The repeated answer-length calculator, a function of the input sampler, the input
  answer-length calculator and `(λ, τ)`. -/
  len : CL.Sampler ℓ → Decider → ℕ → ℕ → Decider
  lenProg : PolyTimeFun (Prog × Prog × ℕ × ℕ) Prog
  lenProg_eq : ∀ (S : CL.Sampler ℓ) (L : Decider) (lam tau : ℕ),
    lenProg (S.prog, L.prog, lam, tau) = (len S L lam tau).prog
  /-- The repeated linear-constraints processor, from the input programs and `(λ, τ)`, in
  polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog × Prog) × ℕ × ℕ) Prog
  output : TailoredVerifier ℓ → ℕ → ℕ → TailoredVerifier ℓ
  output_sampler : ∀ (V : TailoredVerifier ℓ) (lam tau : ℕ),
    (output V lam tau).sampler = sampler V.sampler lam tau
  output_len : ∀ (V : TailoredVerifier ℓ) (lam tau : ℕ),
    (output V lam tau).len = len V.sampler V.len lam tau
  output_lp : ∀ (V : TailoredVerifier ℓ) (lam tau : ℕ),
    (output V lam tau).lp.prog = compute (V.progs, lam, tau)
  /-- The complexity clause: within a polynomial of `k(n)`, the input's budget and the input's
  description length, at degree `deg (k + 1)`, with lengths at most `k(n)` times the input's. -/
  within : ∀ (V : TailoredVerifier ℓ) (lam tau n : ℕ) (R : Budget), V.Within n R →
    (output V lam tau).Within n
      ⟨bound.eval (TailoredRepetition.arg lam tau n R V.size),
        bound.eval (TailoredRepetition.arg lam tau n R V.size),
        bound.eval (TailoredRepetition.arg lam tau n R V.size), deg * (R.k + 1),
        Repetition.reps lam tau n * R.B⟩
  /-- The repeated calculator halts where the input's does. -/
  len_total : ∀ (V : TailoredVerifier ℓ) (lam tau n : ℕ),
    LenTotal V.len n (V.sampler.dim n) →
      LenTotal (output V lam tau).len n ((output V lam tau).sampler.dim n)
  /-- **Completeness.** -/
  completeness : ∀ (V : TailoredVerifier ℓ) (lam tau n : ℕ),
    V.HasPerfectZPC n → (output V lam tau).HasPerfectZPC n
  /-- **Soundness.** For an input whose lengths are at most `B`, `val*(𝒱_n) ≤ 1 - ε` gives
  `val*(𝒱^rep_n) ≤ exp(-c ε^13 k(n) / (B + 1))`; the constant absorbs the factor between the
  bound on each kind of variable and the bound on the answers. -/
  soundness : ∀ (V : TailoredVerifier ℓ) (lam tau n B : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    LenBound V.len n B → V.valStar n ≤ 1 - ε →
    (output V lam tau).valStar n ≤ Repetition.soundBound c ε (Repetition.reps lam tau n) B

end MIPRE.Tailored

end


