-- Prove2me | Definitions.hex_3f.hex_38.Def_NCTBatch047
-- name    : NCTBatch047
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:11:39.018956+00:00
-- url     : https://prove2.me/theorems/3f384e97-7acc-5158-87cb-6330d5fd404f
-- title:
--   Algebraic constraints for succinct verifier tables
-- statement:
--   Boolean circuits and succinct formulas describe acceptance of local tests. Finite presentations handle products, padding, and removal of types. These operations express a verifier computation using the algebraic constraints of the proof system.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/InputRouting.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.PcpAlgebra, MIPRE.Foundations.CL.Detyping, MIPRE.Foundations.CL.Product, MIPRE.Foundations.SAT.Circuit, MIPRE.Foundations.CL.TypedSampler.

import Mathlib.Algebra.Field.ZMod
import Definitions.hex_5e.hex_39.Def_NCTBatch039
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_26.hex_f0.Def_NCTBatch028
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.SAT.PcpAlgebra -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# The algebraic tests of the classical PCP

The formula test and Boolean-cube zero test from `thm:pcp-decider`. These lemmas
concern polynomials and their evaluations. Circuit padding, the embedding of the
five answer blocks, and the verifier's ambient program are separate obligations.
-/

noncomputable section

namespace MIPRE.SAT.PcpAlgebra

open Finset MvPolynomial LowDegree

variable {F : Type*} [Field F] {m : ℕ}

/-- The constraint polynomial: a clause is violated exactly when all five factors
are nonzero on the Boolean cube and its describing formula accepts. -/
def constraint (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) : MvPolynomial (Fin m) F :=
  φ * ∏ i, (g i - X (sign i))

/-- The polynomial reconstructed from the claimed zero-basis certificates. -/
def zeroCombination (c : Fin m → MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  ∑ i, c i * cubeZero i

@[simp] theorem eval_zeroCombination_cube (c : Fin m → MvPolynomial (Fin m) F)
    (y : Fin m → Bool) : eval (pt y) (zeroCombination c) = 0 := by
  simp [zeroCombination]

/-- The two equalities tested by the algebraic verifier at one point. -/
def Accepts (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) (c₀ : MvPolynomial (Fin m) F)
    (c : Fin m → MvPolynomial (Fin m) F) (z : Fin m → F) : Prop :=
  eval z c₀ = eval z (constraint φ g sign) ∧ eval z c₀ = eval z (zeroCombination c)

/-- Completeness of both algebraic tests, including the certificate degree bound. -/
theorem completeness (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) {d : ℕ}
    (hdeg : ∀ j, (constraint φ g sign).degreeOf j ≤ d)
    (hzero : ∀ y : Fin m → Bool, eval (pt y) (constraint φ g sign) = 0) :
    ∃ c : Fin m → MvPolynomial (Fin m) F,
      (∀ i j, (c i).degreeOf j ≤ d) ∧
      ∀ z, Accepts φ g sign (constraint φ g sign) c z := by
  obtain ⟨c, hc, hd⟩ := exists_zero_basis _ hdeg hzero
  refine ⟨c, hd, fun z => ⟨rfl, ?_⟩⟩
  exact congrArg (eval z) hc

/-- The conservative individual-degree bound used in the source's soundness proof.
It does not rely on disjointness of the five blocks. -/
theorem degreeOf_constraint_le (φ : MvPolynomial (Fin m) F)
    (g : Fin 5 → MvPolynomial (Fin m) F) (sign : Fin 5 → Fin m) {d : ℕ}
    (hφ : ∀ j, φ.degreeOf j ≤ 6) (hg : ∀ i j, (g i).degreeOf j ≤ d) (j : Fin m) :
    (constraint φ g sign).degreeOf j ≤ 6 + 5 * max d 1 := by
  apply (degreeOf_mul_le j _ _).trans
  apply Nat.add_le_add (hφ j)
  apply (degreeOf_prod_le j univ _).trans
  calc
    (∑ i : Fin 5, (g i - X (sign i)).degreeOf j) ≤ ∑ _i : Fin 5, max d 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply (degreeOf_sub_le j _ _).trans
      apply max_le_max (hg i j)
      by_cases h : j = sign i
      · simp [h]
      · simp [degreeOf_X_of_ne h]
    _ = 5 * max d 1 := by simp

theorem degreeOf_zeroCombination_le (c : Fin m → MvPolynomial (Fin m) F) {d : ℕ}
    (hc : ∀ i j, (c i).degreeOf j ≤ d) (j : Fin m) :
    (zeroCombination c).degreeOf j ≤ d + 2 := by
  apply (degreeOf_sum_le j univ _).trans
  apply Finset.sup_le
  intro i _
  apply (degreeOf_mul_le j _ _).trans
  apply Nat.add_le_add (hc i j)
  have hx : (X i : MvPolynomial (Fin m) F).degreeOf j ≤ 1 := by
    by_cases h : j = i
    · simp [h]
    · simp [degreeOf_X_of_ne h]
  exact (degreeOf_mul_le j _ _).trans
    (Nat.add_le_add hx ((degreeOf_sub_le j 1 (X i)).trans (by simpa using hx)))

/-- Soundness first forces both tested polynomial identities. -/
theorem identities_of_majority [Fintype F] [DecidableEq F]
    (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) (c₀ : MvPolynomial (Fin m) F)
    (c : Fin m → MvPolynomial (Fin m) F) {d : ℕ}
    (hφ : ∀ j, φ.degreeOf j ≤ 6) (hg : ∀ i j, (g i).degreeOf j ≤ d)
    (hc₀ : ∀ j, c₀.degreeOf j ≤ d) (hc : ∀ i j, (c i).degreeOf j ≤ d)
    (hq : 2 * (m * (6 + 5 * max d 1)) ≤ Fintype.card F)
    (S : Finset (Fin m → F)) (hS : ∀ z ∈ S, Accepts φ g sign c₀ c z)
    (hmajority : Fintype.card F ^ m < 2 * S.card) :
    c₀ = constraint φ g sign ∧ c₀ = zeroCombination c := by
  have hd : d ≤ 6 + 5 * max d 1 := by have := le_max_left d 1; omega
  have hd' : d + 2 ≤ 6 + 5 * max d 1 := by have := le_max_left d 1; omega
  constructor
  · exact eq_of_majority_subset (fun j => (hc₀ j).trans hd)
      (degreeOf_constraint_le φ g sign hφ hg) hq S (fun z hz => (hS z hz).1) hmajority
  · exact eq_of_majority_subset (fun j => (hc₀ j).trans hd)
      (fun j => (degreeOf_zeroCombination_le c hc j).trans hd') hq S
      (fun z hz => (hS z hz).2) hmajority

/-- On every described Boolean clause, an identity certificate forces one answer
polynomial to match its sign. This is the clause-satisfaction step of decoding. -/
theorem clause_satisfied_of_identities
    (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) (c : Fin m → MvPolynomial (Fin m) F)
    (h : constraint φ g sign = zeroCombination c) (y : Fin m → Bool)
    (hφ : eval (pt y) φ = 1) :
    ∃ i : Fin 5, eval (pt y) (g i) = ofBool (y (sign i)) := by
  have hz : eval (pt y) (constraint φ g sign) = 0 := by rw [h]; simp
  simp only [constraint, map_mul, map_prod, map_sub, eval_X, hφ, one_mul] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- The satisfying literal survives Boolean decoding, including when other answer
evaluations at the same point are not Boolean. -/
theorem clause_decoded_of_identities [DecidableEq F]
    (φ : MvPolynomial (Fin m) F) (g : Fin 5 → MvPolynomial (Fin m) F)
    (sign : Fin 5 → Fin m) (c : Fin m → MvPolynomial (Fin m) F)
    (h : constraint φ g sign = zeroCombination c) (y : Fin m → Bool)
    (hφ : eval (pt y) φ = 1) :
    ∃ i : Fin 5, coded (g i) y = ofBool (y (sign i)) := by
  obtain ⟨i, hi⟩ := clause_satisfied_of_identities φ g sign c h y hφ
  exact ⟨i, coded_eq_of_eval_eq_ofBool (g i) y _ hi⟩

end MIPRE.SAT.PcpAlgebra

end

end

/- MIPRE.Foundations.CL.Detyping -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Detyped conditionally linear functions

The construction of `types.tex`, `def:detyped-CL`: run the graph sampler,
then the selected typed presentation on an independent register. An invalid
graph view selects a zero presentation that still consumes the whole content
register. The conditional law retains the common content seed of both players.

This file constructs the presentations and proves their law. The ambient
program and its runtime are the separate `lem:detype-sampler` obligation.
-/

noncomputable section

namespace MIPRE.CL

open Finset Classical

set_option linter.unusedSectionVars false

namespace CLFun

variable {F ι : Type*} [Semiring F] [DecidableEq ι]

/-- A zero presentation whose first factor consumes `S`, with empty later factors. -/
def zeroOn (S : Finset ι) : (ℓ : ℕ) → CLFun F ι ℓ
  | 0 => .zero
  | ℓ + 1 => .cons S 0 fun _ => zeroOn ∅ ℓ

/-- The zero fallback still partitions all registers when at least one level is available. -/
theorem zeroOn_exactlyOn (S : Finset ι) (ℓ : ℕ) (h : ℓ = 0 → S = ∅) :
    (zeroOn (F := F) S ℓ).ExactlyOn S := by
  induction ℓ generalizing S with
  | zero => exact h rfl
  | succ ℓ ih =>
    refine ⟨Subset.refl S, fun _ => ?_⟩
    simpa using ih ∅ (fun _ => rfl)

/-- Every marginal of the fallback returns zero. -/
theorem eval_truncate_zeroOn [Fintype ι] (S : Finset ι) (ℓ j : ℕ) (x : ι → F) :
    ((zeroOn S ℓ).truncate j).eval x = 0 := by
  induction j generalizing S ℓ x with
  | zero => simp
  | succ j ih =>
    cases ℓ with
    | zero => exact eval_truncate_zero _ _ _
    | succ ℓ => simp [zeroOn, ih]

@[simp] theorem eval_zeroOn [Fintype ι] (S : Finset ι) (ℓ : ℕ) (x : ι → F) :
    (zeroOn S ℓ).eval x = 0 := by
  simpa using eval_truncate_zeroOn S ℓ ℓ x

/-- Fallback linear queries are zero for all prefixes and levels. -/
theorem mapOfPrefix_zeroOn [Fintype ι] (S : Finset ι) (ℓ j : ℕ) (x : ι → F) :
    (zeroOn (F := F) S ℓ).mapOfPrefix j x = 0 := by
  induction ℓ generalizing S j x with
  | zero => rfl
  | succ ℓ ih =>
    cases j with
    | zero => rfl
    | succ j => simp [zeroOn, ih]

/-- Only the first fallback level has a nonempty factor. -/
theorem factorOfPrefix_zeroOn [Fintype ι] (S : Finset ι) (ℓ j : ℕ) (x : ι → F) :
    (zeroOn (F := F) S ℓ).factorOfPrefix j x = if ℓ = 0 ∨ j ≠ 0 then ∅ else S := by
  induction ℓ generalizing S j x with
  | zero => simp [zeroOn]
  | succ ℓ ih => cases j <;> simp [zeroOn, ih]

end CLFun

namespace Detyping

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

/-- The graph register followed by the content register. -/
abbrev Coord (T ι : Type*) := Graph.Coord T ⊕ ι

/-- A graph view selects its decoded vertex exactly when its opposite neighbor bit is one.
On graph-sampler outputs this is the paper's nonzero opposite-block test. -/
def select (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) : Option T :=
  match Graph.decode E (fun p => g (w, p)) with
  | some u => if g (!w, (true, u)) = 1 then some u else none
  | none => none

/-- The exact specification of successful type selection. -/
theorem select_eq_some_iff (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) (u : T) :
    select E w g = some u ↔
      (fun p => g (w, p)) = Graph.encode E u ∧ g (!w, (true, u)) = 1 := by
  unfold select
  cases hd : Graph.decode E (fun p => g (w, p)) with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hu
    have := (Graph.decode_eq_some_iff E _ u).mpr hu
    rw [hd] at this
    cases this
  | some v =>
    have hv := (Graph.decode_eq_some_iff E _ v).mp hd
    by_cases hb : g (!w, (true, v)) = 1
    · simp only [if_pos hb, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hv, hb⟩
      · intro hu
        exact Graph.encode_injective E (hv.symm.trans hu.1)
    · simp only [if_neg hb, reduceCtorEq, false_iff, not_and]
      intro hu hbit
      have h := Graph.encode_injective E (hv.symm.trans hu)
      subst v
      exact hb hbit

/-- Type selection is unchanged by passing from a seed to the sampled graph view. -/
theorem select_output (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) : select E w ((Graph.presentation E w).eval g) = select E w g := by
  have hsome : ∀ u, select E w ((Graph.presentation E w).eval g) = some u ↔
      select E w g = some u := by
    intro u
    rw [select_eq_some_iff, select_eq_some_iff]
    have hown : (fun p => (Graph.presentation E w).eval g (w, p)) = fun p => g (w, p) :=
      funext (Graph.presentation_eval_own E w g)
    rw [hown]
    constructor <;> rintro ⟨hu, hb⟩ <;> refine ⟨hu, ?_⟩
    · rwa [Graph.presentation_eval_bit E w g hu] at hb
    · rwa [Graph.presentation_eval_bit E w g hu]
  cases h : select E w g with
  | some u => exact (hsome u).mpr h
  | none =>
    cases h' : select E w ((Graph.presentation E w).eval g) with
    | none => rfl
    | some u => have he := (hsome u).mp h'; rw [h] at he; cases he

/-- Selection fails exactly on locally invalid seeds. -/
theorem select_eq_none_iff (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) : select E w g = none ↔ ¬Graph.localValid E w g := by
  rw [Graph.localValid]
  constructor
  · intro hn ⟨u, hu⟩
    have he := (select_eq_some_iff E w g u).mpr hu
    rw [hn] at he
    cases he
  · intro hn
    cases h : select E w g with
    | none => rfl
    | some u => exact False.elim (hn ⟨u, (select_eq_some_iff E w g u).mp h⟩)

/-- The selected content presentation, with a register-consuming zero fallback. -/
def selected {ℓ : ℕ} (P : T → CLFun (ZMod 2) ι ℓ) (u : Option T) : CLFun (ZMod 2) ι ℓ :=
  match u with
  | some t => P t
  | none => CLFun.zeroOn univ ℓ

/-- The detyped presentation has the two graph levels followed by the typed levels. -/
def presentation {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) : CLFun (ZMod 2) (Coord T ι) (ℓ + 2) :=
  ((Graph.presentation E w).embed .inl).concat fun x =>
    (selected P (select E w (pull .inl x))).embed .inr

/-- The graph and content registers are disjoint. -/
theorem disjoint_registers :
    Disjoint ((univ : Finset (Graph.Coord T)).map (Function.Embedding.inl (β := ι)))
      ((univ : Finset ι).map Function.Embedding.inr) := by
  simp [Finset.disjoint_left]

/-- The graph and content registers exhaust the ambient space. -/
theorem union_registers :
    ((univ : Finset (Graph.Coord T)).map (Function.Embedding.inl (β := ι))) ∪
      ((univ : Finset ι).map Function.Embedding.inr) = univ := by
  ext x
  cases x <;> simp

/-- The full detyped sampler partitions its registers on every branch, including rejection. -/
theorem presentation_exactlyOn {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ) :
    (presentation E w P).ExactlyOn univ := by
  have hs : ∀ u, (selected P u).ExactlyOn univ := by
    intro u
    cases u with
    | none => exact CLFun.zeroOn_exactlyOn _ _ (fun h => False.elim (by omega))
    | some t => exact hP t
  rw [presentation, ← union_registers (T := T) (ι := ι)]
  exact ((Graph.presentation_exactlyOn E w).embed .inl).concat
    (fun x => (hs _).embed .inr) disjoint_registers

/-- The output consists of the sampled graph view and exactly the selected typed output. -/
theorem presentation_eval {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (x : Coord T ι → ZMod 2) :
    (presentation E w P).eval x = Sum.elim
      ((Graph.presentation E w).eval (pull .inl x))
      ((selected P (select E w (pull .inl x))).eval (pull .inr x)) := by
  have hs : ∀ u, (selected P u).ExactlyOn univ := by
    intro u
    cases u with
    | none => exact CLFun.zeroOn_exactlyOn _ _ (fun h => False.elim (by omega))
    | some t => exact hP t
  rw [presentation, CLFun.SupportedOn.eval_concat
    ((Graph.presentation_exactlyOn E w).embed .inl).supportedOn
    (fun x => ((hs _).embed .inr).supportedOn) disjoint_registers]
  simp only [CLFun.eval_embed, pull_push, select_output]
  funext j
  cases j <;> simp

/-- The ambient dimension is exactly the graph dimension plus the content dimension. -/
theorem card_coord : Fintype.card (Coord T ι) = 4 * Fintype.card T + Fintype.card ι := by
  simp [Coord, Graph.Coord]
  omega

end Detyping
end MIPRE.CL

end
end

/- MIPRE.Foundations.CL.Product -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Padding to a given level, and the product of two presentations

Two constructions the answer-reduced sampler needs (`sec:ar-verifier`, `ld_compiler.tex`): its
CL functions are the direct sums of the oracularized sampler's, with `ℓ` levels, and the
downsized PCP sampler's, with three, on disjoint registers, at the common level `max ℓ 3`.

* `CLFun.liftTo T L h P` pads `P` with trivial levels to exactly `L ≥ ℓ` levels (`liftN` pads by
  a number of levels, and `ℓ + (L - ℓ)` is not `L` by definition, so the level is cast along
  `castLevel`). Evaluation and exactness are unchanged (`eval_liftTo`, `ExactlyOn.liftTo`).
* `CLFun.prod P Q` is the presentation on `ι ⊕ κ` running `P` on the left coordinates and `Q` on
  the right: the paper's direct sum on `V₁ ⊕ V₂`, as `directSum` of the two embeddings. It is
  exact on everything when both are (`ExactlyOn.prod`), and evaluates componentwise
  (`eval_prod`).
-/

noncomputable section

namespace MIPRE.CL.CLFun

open Finset

variable {F : Type*} [Semiring F] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ## Casting and padding the level -/

/-- A presentation with `a` levels as one with `b = a` levels. -/
def castLevel {a b : ℕ} (h : a = b) (P : CLFun F ι a) : CLFun F ι b := h ▸ P

theorem ExactlyOn.castLevel {a b : ℕ} (h : a = b) {P : CLFun F ι a} {T : Finset ι}
    (hP : P.ExactlyOn T) : (P.castLevel h).ExactlyOn T := by
  subst h; exact hP

@[simp] theorem eval_castLevel [Fintype ι] {a b : ℕ} (h : a = b) (P : CLFun F ι a) (x : ι → F) :
    (P.castLevel h).eval x = P.eval x := by
  subst h; rfl

@[simp] theorem truncate_castLevel {a b : ℕ} (h : a = b) (P : CLFun F ι a) (j : ℕ) :
    (P.castLevel h).truncate j = P.truncate j := by
  subst h; rfl

@[simp] theorem factorOfPrefix_castLevel [Fintype ι] {a b : ℕ} (h : a = b) (P : CLFun F ι a)
    (j : ℕ) (u : ι → F) : (P.castLevel h).factorOfPrefix j u = P.factorOfPrefix j u := by
  subst h; rfl

@[simp] theorem mapOfPrefix_castLevel [Fintype ι] {a b : ℕ} (h : a = b) (P : CLFun F ι a)
    (j : ℕ) (u : ι → F) : (P.castLevel h).mapOfPrefix j u = P.mapOfPrefix j u := by
  subst h; rfl

variable {ℓ : ℕ}

/-- **Pad to exactly `L` levels**, the extra levels trivial on `V_T`. -/
def liftTo (T : Finset ι) (L : ℕ) (h : ℓ ≤ L) (P : CLFun F ι ℓ) : CLFun F ι L :=
  (P.liftN T (L - ℓ)).castLevel (Nat.add_sub_cancel' h)

theorem ExactlyOn.liftTo {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (L : ℕ)
    (h : ℓ ≤ L) : (P.liftTo T L h).ExactlyOn T :=
  (hP.liftN _).castLevel _

@[simp] theorem eval_liftTo [Fintype ι] (T : Finset ι) (L : ℕ) (h : ℓ ≤ L) (P : CLFun F ι ℓ)
    (x : ι → F) : (P.liftTo T L h).eval x = P.eval x := by
  simp [liftTo]

/-! ## The product of two presentations -/

/-- **The product**: `P` on the left coordinates, `Q` on the right. -/
def prod (P : CLFun F ι ℓ) (Q : CLFun F κ ℓ) : CLFun F (ι ⊕ κ) ℓ :=
  (P.embed (Function.Embedding.inl)).directSum (Q.embed (Function.Embedding.inr))

omit [DecidableEq ι] [DecidableEq κ] in
theorem disjoint_map_inl_inr (S : Finset ι) (S' : Finset κ) :
    Disjoint (S.map Function.Embedding.inl) (S'.map Function.Embedding.inr) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, -, h⟩ := Finset.mem_map.mp ha'
  cases h

theorem ExactlyOn.prod [Fintype ι] [Fintype κ] {P : CLFun F ι ℓ} {Q : CLFun F κ ℓ}
    (hP : P.ExactlyOn univ) (hQ : Q.ExactlyOn univ) : (P.prod Q).ExactlyOn univ := by
  have h := (hP.embed Function.Embedding.inl).directSum (hQ.embed Function.Embedding.inr)
    (disjoint_map_inl_inr _ _)
  have hu : (univ : Finset ι).map Function.Embedding.inl ∪ (univ : Finset κ).map
      Function.Embedding.inr = univ := by
    ext a; rcases a with i | j <;> simp
  rwa [hu] at h

theorem eval_prod [Fintype ι] [Fintype κ] (P : CLFun F ι ℓ) (Q : CLFun F κ ℓ)
    (hP : P.ExactlyOn univ) (hQ : Q.ExactlyOn univ) (x : ι ⊕ κ → F) :
    (P.prod Q).eval x
      = Sum.elim (P.eval (fun i => x (.inl i))) (Q.eval (fun j => x (.inr j))) := by
  rw [prod, SupportedOn.eval_directSum ((hP.embed _).supportedOn) ((hQ.embed _).supportedOn)
    (disjoint_map_inl_inr _ _), eval_embed, eval_embed]
  funext a
  rcases a with i | j
  · simp only [Pi.add_apply, push_inl_left, push_inr_left, add_zero, Sum.elim_inl]
    rfl
  · simp only [Pi.add_apply, push_inl_right, push_inr_right, zero_add, Sum.elim_inr]
    rfl

/-! ## The queries of a direct sum

A sampler answers marginal, linear-map and factor queries (`truncate`, `mapOfPrefix`,
`factorOfPrefix`). For a direct sum of presentations on disjoint register subspaces each query is
answered componentwise; for a padded presentation, as for the unpadded one. -/

variable [Fintype ι]

/-- A presentation on `V_T` reads its prefix only on `T`. -/
theorem SupportedOn.factorOfPrefix_proj {P : CLFun F ι ℓ} {T U : Finset ι} (hP : P.SupportedOn T)
    (h : T ⊆ U) (j : ℕ) (u : ι → F) : P.factorOfPrefix j (proj U u) = P.factorOfPrefix j u := by
  induction P generalizing T U j u with
  | zero => rfl
  | cons S L next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases j with
    | zero => rfl
    | succ j =>
      have h₁ : T \ S ⊆ Sᶜ ∩ U := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hi.2, h hi.1⟩
      have h₂ : T \ S ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      simp only [factorOfPrefix_cons_succ, proj_proj_of_subset (hS.trans h), proj_proj]
      rw [ih _ (hnext _) h₁, ih _ (hnext _) h₂]

/-- A presentation on `V_T` reads its prefix only on `T`. -/
theorem SupportedOn.mapOfPrefix_proj {P : CLFun F ι ℓ} {T U : Finset ι} (hP : P.SupportedOn T)
    (h : T ⊆ U) (j : ℕ) (u : ι → F) : P.mapOfPrefix j (proj U u) = P.mapOfPrefix j u := by
  induction P generalizing T U j u with
  | zero => rfl
  | cons S L next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases j with
    | zero => rfl
    | succ j =>
      have h₁ : T \ S ⊆ Sᶜ ∩ U := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hi.2, h hi.1⟩
      have h₂ : T \ S ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      simp only [mapOfPrefix_cons_succ, proj_proj_of_subset (hS.trans h), proj_proj]
      rw [ih _ (hnext _) h₁, ih _ (hnext _) h₂]

theorem sdiff_subset_compl_union {S S' T T' : Finset ι} (hS' : S' ⊆ T')
    (hTT' : Disjoint T T') : T \ S ⊆ (S ∪ S')ᶜ := fun i hi => by
  rw [Finset.mem_sdiff] at hi
  rw [Finset.mem_compl, Finset.mem_union]
  exact fun h => h.elim hi.2 fun h' => Finset.disjoint_left.mp hTT' hi.1 (hS' h')

theorem sdiff_subset_compl {S T : Finset ι} : T \ S ⊆ Sᶜ := fun _ hi =>
  Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2

theorem factorOfPrefix_directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (hQ : Q.SupportedOn T') (hTT' : Disjoint T T') (j : ℕ) (u : ι → F) :
    (P.directSum Q).factorOfPrefix j u = P.factorOfPrefix j u ∪ Q.factorOfPrefix j u := by
  induction P generalizing T T' j u with
  | zero => rw [Q.eq_zero]; simp
  | cons S L next ih =>
    cases Q with
    | cons S' L' next' =>
      obtain ⟨hS, hnext⟩ := hP
      obtain ⟨hS', hnext'⟩ := hQ
      cases j with
      | zero => rfl
      | succ j =>
        simp only [directSum_cons, factorOfPrefix_cons_succ,
          proj_proj_of_subset Finset.subset_union_left,
          proj_proj_of_subset Finset.subset_union_right]
        rw [ih _ (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT')),
          (hnext _).factorOfPrefix_proj (sdiff_subset_compl_union hS' hTT'),
          (hnext' _).factorOfPrefix_proj (Finset.union_comm S S' ▸
            sdiff_subset_compl_union hS hTT'.symm),
          (hnext _).factorOfPrefix_proj sdiff_subset_compl,
          (hnext' _).factorOfPrefix_proj sdiff_subset_compl]

theorem mapOfPrefix_directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (hQ : Q.SupportedOn T') (hTT' : Disjoint T T') (j : ℕ) (u : ι → F) :
    (P.directSum Q).mapOfPrefix j u = P.mapOfPrefix j u + Q.mapOfPrefix j u := by
  induction P generalizing T T' j u with
  | zero => rw [Q.eq_zero]; simp
  | cons S L next ih =>
    cases Q with
    | cons S' L' next' =>
      obtain ⟨hS, hnext⟩ := hP
      obtain ⟨hS', hnext'⟩ := hQ
      cases j with
      | zero => rfl
      | succ j =>
        simp only [directSum_cons, mapOfPrefix_cons_succ,
          proj_proj_of_subset Finset.subset_union_left,
          proj_proj_of_subset Finset.subset_union_right]
        rw [ih _ (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT')),
          (hnext _).mapOfPrefix_proj (sdiff_subset_compl_union hS' hTT'),
          (hnext' _).mapOfPrefix_proj (Finset.union_comm S S' ▸
            sdiff_subset_compl_union hS hTT'.symm),
          (hnext _).mapOfPrefix_proj sdiff_subset_compl,
          (hnext' _).mapOfPrefix_proj sdiff_subset_compl]

theorem eval_truncate_directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (hQ : Q.SupportedOn T') (hTT' : Disjoint T T') (j : ℕ) (x : ι → F) :
    ((P.directSum Q).truncate j).eval x = (P.truncate j).eval x + (Q.truncate j).eval x := by
  induction j generalizing ℓ P Q T T' x with
  | zero => simp
  | succ j ih =>
    cases P with
    | zero => rw [Q.eq_zero]; simp [eval_truncate_zero]
    | cons S L next =>
      cases Q with
      | cons S' L' next' =>
        obtain ⟨hS, hnext⟩ := hP
        obtain ⟨hS', hnext'⟩ := hQ
        have hSS' : Disjoint S S' :=
          Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hS' hTT')
        have h₁ : proj S (L.directSum L' x) = L x := by
          rw [RegLinear.directSum_apply, map_add, L.proj_apply, L'.proj_apply_of_disjoint hSS',
            add_zero]
        have h₂ : proj S' (L.directSum L' x) = L' x := by
          rw [RegLinear.directSum_apply, map_add, L.proj_apply_of_disjoint hSS'.symm,
            L'.proj_apply, zero_add]
        rw [directSum_cons, truncate_succ_cons, eval_cons, h₁, h₂,
          ih (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
            (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT')),
          truncate_succ_cons, truncate_succ_cons, eval_cons, eval_cons,
          RegLinear.directSum_apply,
          ((hnext _).truncate j).eval_proj_of_subset (sdiff_subset_compl_union hS' hTT'),
          ((hnext' _).truncate j).eval_proj_of_subset (Finset.union_comm S S' ▸
            sdiff_subset_compl_union hS hTT'.symm),
          ((hnext _).truncate j).eval_proj_of_subset sdiff_subset_compl,
          ((hnext' _).truncate j).eval_proj_of_subset sdiff_subset_compl,
          add_add_add_comm]

/-! ## The queries of a padded presentation -/

theorem eval_truncate_lift (T : Finset ι) (P : CLFun F ι ℓ) (j : ℕ) (x : ι → F) :
    ((P.lift T).truncate j).eval x = (P.truncate j).eval x := by
  induction j generalizing ℓ P T x with
  | zero => simp
  | succ j ih =>
    cases P with
    | zero => simp [lift, eval_truncate_zero]
    | cons S L next => simp only [lift, truncate_succ_cons, eval_cons, ih]

theorem factorOfPrefix_lift {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (j : ℕ)
    (u : ι → F) : (P.lift T).factorOfPrefix j u = P.factorOfPrefix j u := by
  induction P generalizing T j u with
  | zero =>
    have hT : T = ∅ := hP
    cases j <;> simp [lift, hT]
  | cons S L next ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ (hP.2 _) _ _

theorem mapOfPrefix_lift (T : Finset ι) (P : CLFun F ι ℓ) (j : ℕ) (u : ι → F) :
    (P.lift T).mapOfPrefix j u = P.mapOfPrefix j u := by
  induction P generalizing T j u with
  | zero => cases j <;> rfl
  | cons S L next ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ _ _ _

theorem eval_truncate_liftN (T : Finset ι) (n : ℕ) (P : CLFun F ι ℓ) (j : ℕ) (x : ι → F) :
    ((P.liftN T n).truncate j).eval x = (P.truncate j).eval x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [liftN, eval_truncate_lift, ih]

theorem factorOfPrefix_liftN {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (n j : ℕ)
    (u : ι → F) : (P.liftN T n).factorOfPrefix j u = P.factorOfPrefix j u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [liftN, factorOfPrefix_lift (hP.liftN n), ih]

theorem mapOfPrefix_liftN (T : Finset ι) (n : ℕ) (P : CLFun F ι ℓ) (j : ℕ) (u : ι → F) :
    (P.liftN T n).mapOfPrefix j u = P.mapOfPrefix j u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [liftN, mapOfPrefix_lift, ih]

@[simp] theorem eval_truncate_liftTo (T : Finset ι) (L : ℕ) (h : ℓ ≤ L) (P : CLFun F ι ℓ) (j : ℕ)
    (x : ι → F) : ((P.liftTo T L h).truncate j).eval x = (P.truncate j).eval x := by
  rw [liftTo, truncate_castLevel, eval_truncate_liftN]

theorem factorOfPrefix_liftTo {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (L : ℕ)
    (h : ℓ ≤ L) (j : ℕ) (u : ι → F) :
    (P.liftTo T L h).factorOfPrefix j u = P.factorOfPrefix j u := by
  rw [liftTo, factorOfPrefix_castLevel, factorOfPrefix_liftN hP]

@[simp] theorem mapOfPrefix_liftTo (T : Finset ι) (L : ℕ) (h : ℓ ≤ L) (P : CLFun F ι ℓ) (j : ℕ)
    (u : ι → F) : (P.liftTo T L h).mapOfPrefix j u = P.mapOfPrefix j u := by
  rw [liftTo, mapOfPrefix_castLevel, mapOfPrefix_liftN]

/-! ## The queries of a product -/

variable [Fintype κ]

theorem eval_truncate_prod (P : CLFun F ι ℓ) (Q : CLFun F κ ℓ) (hP : P.ExactlyOn univ)
    (hQ : Q.ExactlyOn univ) (j : ℕ) (x : ι ⊕ κ → F) :
    ((P.prod Q).truncate j).eval x
      = Sum.elim ((P.truncate j).eval (fun i => x (.inl i)))
          ((Q.truncate j).eval (fun i => x (.inr i))) := by
  rw [prod, eval_truncate_directSum ((hP.embed _).supportedOn) ((hQ.embed _).supportedOn)
    (disjoint_map_inl_inr _ _), eval_truncate_embed, eval_truncate_embed]
  funext a
  rcases a with i | i
  · simp only [Pi.add_apply, push_inl_left, push_inr_left, add_zero, Sum.elim_inl]
    rfl
  · simp only [Pi.add_apply, push_inl_right, push_inr_right, zero_add, Sum.elim_inr]
    rfl

theorem factorOfPrefix_prod (P : CLFun F ι ℓ) (Q : CLFun F κ ℓ) (hP : P.ExactlyOn univ)
    (hQ : Q.ExactlyOn univ) (j : ℕ) (u : ι ⊕ κ → F) :
    (P.prod Q).factorOfPrefix j u
      = (P.factorOfPrefix j (fun i => u (.inl i))).map Function.Embedding.inl ∪
          (Q.factorOfPrefix j (fun i => u (.inr i))).map Function.Embedding.inr := by
  rw [prod, factorOfPrefix_directSum ((hP.embed _).supportedOn) ((hQ.embed _).supportedOn)
    (disjoint_map_inl_inr _ _), factorOfPrefix_embed, factorOfPrefix_embed]
  rfl

theorem mapOfPrefix_prod (P : CLFun F ι ℓ) (Q : CLFun F κ ℓ) (hP : P.ExactlyOn univ)
    (hQ : Q.ExactlyOn univ) (j : ℕ) (u y : ι ⊕ κ → F) :
    (P.prod Q).mapOfPrefix j u y
      = Sum.elim (P.mapOfPrefix j (fun i => u (.inl i)) (fun i => y (.inl i)))
          (Q.mapOfPrefix j (fun i => u (.inr i)) (fun i => y (.inr i))) := by
  rw [prod, mapOfPrefix_directSum ((hP.embed _).supportedOn) ((hQ.embed _).supportedOn)
    (disjoint_map_inl_inr _ _), LinearMap.add_apply, mapOfPrefix_embed, mapOfPrefix_embed]
  funext a
  rcases a with i | i
  · simp only [Pi.add_apply, push_inl_left, push_inr_left, add_zero, Sum.elim_inl]
    rfl
  · simp only [Pi.add_apply, push_inl_right, push_inr_right, zero_add, Sum.elim_inr]
    rfl

end MIPRE.CL.CLFun

end

end

/- MIPRE.Foundations.SAT.Circuit -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Boolean circuits as data

The circuits of the succinct Cook–Levin theorem (`planning/succinct-cook-levin.md`, S0;
`answer_reduction.tex` `sec:ar-tms`): a circuit is a list of gates in topological order,
each gate reading input bits or the values of earlier gates, the last gate being the output.
Fan-in is at most two by the shape of the gates; fan-out at most two and a terminal output
gate are the well-formedness conditions (`Circuit.WellFormed`) that the arithmetization of
the Tseitin formula needs for its individual-degree bound (`prop:tseitin-arith-degree`).
The gate count is the paper's size parameter `s`. Circuits are first-order data with a
`SizedEncoding`, so that a program of the ambient model can output one
(`MIPRE.SAT.SuccinctCookLevin.describe`).
-/

namespace MIPRE.SAT

open Cost

/-- A gate: an input bit, a constant, or a binary/unary gate on the values of earlier
gates, named by their positions in the gate list. -/
inductive Gate where
  | input (i : ℕ)
  | const (b : Bool)
  | and (u v : ℕ)
  | or (u v : ℕ)
  | not (u : ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace Gate

/-- The gates a gate reads, with multiplicity. -/
def refs : Gate → List ℕ
  | input _ => []
  | const _ => []
  | and u v => [u, v]
  | or u v => [u, v]
  | not u => [u]

/-- The value of a gate given the input bits `x` and the values `vals` of the earlier gates
(a missing reference reads `false`). -/
def eval (x : ℕ → Bool) (vals : List Bool) : Gate → Bool
  | input i => x i
  | const b => b
  | and u v => vals.getD u false && vals.getD v false
  | or u v => vals.getD u false || vals.getD v false
  | not u => !(vals.getD u false)

/-- Gates as data: a tag and a payload. -/
def toData : Gate → Data
  | input i => .cons (.ofNat 0) (encode i)
  | const b => .cons (.ofNat 1) (encode b)
  | and u v => .cons (.ofNat 2) (encode (u, v))
  | or u v => .cons (.ofNat 3) (encode (u, v))
  | not u => .cons (.ofNat 4) (encode u)

/-- Decoding gates. -/
def ofData? : Data → Option Gate
  | .cons t p =>
    if t = .ofNat 0 then (decode p : Option ℕ).map input
    else if t = .ofNat 1 then (decode p : Option Bool).map const
    else if t = .ofNat 2 then (decode p : Option (ℕ × ℕ)).map fun q => and q.1 q.2
    else if t = .ofNat 3 then (decode p : Option (ℕ × ℕ)).map fun q => or q.1 q.2
    else if t = .ofNat 4 then (decode p : Option ℕ).map not
    else none
  | .nil => none

theorem ofData?_toData (g : Gate) : ofData? g.toData = some g := by
  cases g <;> simp [toData, ofData?, Data.ofNat, SizedEncoding.decode_encode]

instance : SizedEncoding Gate where
  encode := toData
  decode := ofData?
  decode_encode := ofData?_toData

end Gate

/-- A list of gates as data. -/
instance instSizedEncodingListGate : SizedEncoding (List Gate) where
  encode := Data.ofList Gate.toData
  decode := Data.toList? Gate.ofData?
  decode_encode := Data.toList?_ofList Gate.ofData?_toData

/-- A Boolean circuit: `inputs` input bits and a list of gates in topological order, the
last gate being the output. -/
structure Circuit where
  /-- The number of input bits. -/
  inputs : ℕ
  /-- The gates, in an order in which every gate reads only earlier ones. -/
  gates : List Gate
  deriving DecidableEq, Repr, Inhabited

namespace Circuit

/-- The value of gate `g` of `C` on the input bits `x`: the gate evaluated on the values of
the earlier gates (a gate beyond the list reads as the constant `false`). -/
def valueAt (C : Circuit) (x : ℕ → Bool) : ℕ → Bool
  | g => (C.gates.getD g (.const false)).eval x (List.ofFn fun k : Fin g => C.valueAt x k)
  decreasing_by exact k.isLt

/-- The output of `C` on the input bits `x`: the value of the last gate (`false` for the
empty circuit). -/
def eval (C : Circuit) (x : ℕ → Bool) : Bool :=
  if C.gates = [] then false else C.valueAt x (C.gates.length - 1)

theorem valueAt_eq (C : Circuit) (x : ℕ → Bool) (g : ℕ) :
    C.valueAt x g = (C.gates.getD g (.const false)).eval x (List.ofFn fun k : Fin g => C.valueAt x k) := by
  rw [valueAt]

/-- The output of `C` on a bit string (missing bits read `false`). -/
def evalBits (C : Circuit) (l : List Bool) : Bool := C.eval fun i => l.getD i false

/-- The number of gates: the paper's size parameter. -/
def size (C : Circuit) : ℕ := C.gates.length

/-- The number of wires leaving gate `u`. -/
def fanout (C : Circuit) (u : ℕ) : ℕ := (C.gates.map fun g => g.refs.count u).sum

/-- Well-formedness (`sec:ar-tms`): every gate reads earlier gates and existing inputs,
fan-out is at most two, the output gate is read by no gate, and there is an output gate. -/
structure WellFormed (C : Circuit) : Prop where
  refs_lt : ∀ (k : ℕ) (h : k < C.gates.length), ∀ u ∈ C.gates[k].refs, u < k
  inputs_lt : ∀ i, Gate.input i ∈ C.gates → i < C.inputs
  fanout_le : ∀ u, C.fanout u ≤ 2
  output_terminal : C.fanout (C.gates.length - 1) = 0
  nonempty : C.gates ≠ []

/-- Circuits as data: the pair of the input count and the gate list. -/
instance : SizedEncoding Circuit where
  encode C := encode (C.inputs, C.gates)
  decode d := (decode d : Option (ℕ × List Gate)).map fun p => ⟨p.1, p.2⟩
  decode_encode C := by
    obtain ⟨n, gs⟩ := C
    simp [SizedEncoding.decode_encode]

end Circuit

/-- The `m`-bit binary encoding of `i` (least significant bit first; `rem:plugging-in-integers`). -/
def bitsOfNat (m i : ℕ) : List Bool := List.ofFn fun k : Fin m => i.testBit k

@[simp] theorem length_bitsOfNat (m i : ℕ) : (bitsOfNat m i).length = m := by
  simp [bitsOfNat]

end MIPRE.SAT

end

/- MIPRE.Foundations.CL.TypedSampler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Typed samplers with an ambient program

The typed version of the sampler interface in `types.tex`. There is a single
program and a common ambient dimension. A dimension query carries no type;
every other query carries the selected type together with the usual query.
-/

namespace MIPRE.CL

open Cost

inductive TypedSampler.Query (T : Type*)
  | dimension
  | atType (type : T) (query : Sampler.Query)

namespace TypedSampler.Query

variable {T : Type*} [SizedEncoding T]

def toData : Query T → Data
  | .dimension => .nil
  | .atType t q => .cons (encode t) (encode q)

def ofData : Data → Option (Query T)
  | .nil => some .dimension
  | .cons t q => (decode t : Option T).bind fun t' =>
      (decode q : Option Sampler.Query).map (Query.atType t')

@[simp] theorem ofData_toData (q : Query T) : ofData (toData q) = some q := by
  cases q <;> simp [toData, ofData, SizedEncoding.decode_encode]

instance : SizedEncoding (Query T) where
  encode := toData
  decode := ofData
  decode_encode := ofData_toData

end TypedSampler.Query

/-- A typed sampler has one executable query interface for all types, rather
than a nonuniform collection of independently chosen programs. -/
structure TypedSampler (ℓ : ℕ) (T : Type*) [SizedEncoding T] where
  prog : Prog
  closed : prog.WellScoped 1
  dim : ℕ → ℕ
  cl : (n : ℕ) → Player → T → CLFun 𝔽₂ (Fin (dim n)) ℓ
  cl_exactlyOn : ∀ n w t, (cl n w t).ExactlyOn Finset.univ
  runs_dimension : ∀ n, ∃ time,
    prog.Runs (encode (n, (TypedSampler.Query.dimension : TypedSampler.Query T)))
      (encode (dim n)) time
  runs_marginal : ∀ n w t j (z : BitStr), 1 ≤ j → j ≤ ℓ → z.length = dim n →
    ∃ time, prog.Runs (encode (n, TypedSampler.Query.atType t (.marginal w j z)))
      (encode (toBits (((cl n w t).truncate j).eval (ofBits (dim n) z)))) time
  runs_linear : ∀ n w t j (u y : BitStr), 1 ≤ j → j ≤ ℓ →
    (∃ x, u = toBits (((cl n w t).truncate (j - 1)).eval x)) → y.length = dim n →
    ∃ time, prog.Runs (encode (n, TypedSampler.Query.atType t (.linear w j u y)))
      (encode (toBits ((cl n w t).mapOfPrefix (j - 1)
        (ofBits (dim n) u) (ofBits (dim n) y)))) time
  runs_factor : ∀ n w t j (u : BitStr), 1 ≤ j → j ≤ ℓ →
    (∃ x, u = toBits (((cl n w t).truncate (j - 1)).eval x)) →
    ∃ time, prog.Runs (encode (n, TypedSampler.Query.atType t (.factor w j u)))
      (encode (indicatorBits ((cl n w t).factorOfPrefix (j - 1) (ofBits (dim n) u)))) time
  halts : ∀ (n : ℕ) (d : Data), Halts prog (.cons (encode n) d)

namespace TypedSampler

variable {ℓ : ℕ} {T : Type*} [SizedEncoding T]

def TimeBoundAt (S : TypedSampler ℓ T) (n B k : ℕ) : Prop :=
  ∀ d, HaltsWithin S.prog (.cons (encode n) d) (B * (d.size + 1) ^ k)

theorem TimeBoundAt.mono {S : TypedSampler ℓ T} {n B k B' k' : ℕ}
    (h : S.TimeBoundAt n B k) (hB : B ≤ B') (hk : k ≤ k') :
    S.TimeBoundAt n B' k' := by
  intro d
  obtain ⟨r, t, ht, hr⟩ := h d
  exact ⟨r, t, ht.trans (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by omega) hk)), hr⟩

end TypedSampler
end MIPRE.CL

end

/- MIPRE.Foundations.SAT.Succinct -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The succinct Cook–Levin theorem: the statement

`MIPRE.SAT.SuccinctCookLevin` is blueprint `thm:succinct-sat` — the paper's
`prop:standard-succinct-sat` (`answer_reduction.tex`, `sec:cook-levin`) — in the vocabulary
of the ambient model: a polynomial-time algorithm that, on a decider `𝒟`, an index `n`, a
time bound `T`, a question length `Q`, a description-length bound `σ` and questions `x, y`,
outputs a circuit `C` on `3m + 3` inputs which succinctly describes a 3SAT formula
`C.formula3 m` on `2^m` variables (`def:succinct-formulas`: `C(i₁, i₂, i₃, o₁, o₂, o₃) = 1`
iff `x_{i₁}^{o₁} ∨ x_{i₂}^{o₂} ∨ x_{i₃}^{o₃}` is a clause), such that

1. for all `a, b ∈ {0,1}^{2T}`, the formula has a satisfying assignment extending `a` and `b`
   on its first `4T` variables iff `a` and `b` are the two-bit tape encodings
   (`tapeBits`: `0 ↦ 00`, `1 ↦ 01`, blank `↦ 10`) of strings of length at most `T` on which
   `𝒟` accepts `(n, x, y, ·, ·)` within cost `T` (`Decider.AcceptsWithin`);
2. `m = O(log T + log σ)` and `2^m ≥ 4T`;
3. `C` has at most `s(n, T, Q, σ) = poly(log n, log T, Q, σ)` gates;
4. the algorithm runs in polynomial time (`PolyTimeFun`, whose bound is a polynomial in the
   size of the input, itself at most `poly(log n, log T, Q, σ)` under the validity
   hypotheses);
5. `m` and `s` are polynomial-time computable from the parameters.

"Within `T` steps" is cost at most `T` in the ambient model, the reading of every time bound
of the pipeline (`Decider.TimeBoundAt`). An instance of this structure is the theorem; its
inhabitation is `planning/succinct-cook-levin.md`. The validity hypotheses `Valid` are the
paper's: `max{Q, 2⌈log n⌉} ≤ T`, `|𝒟| ≤ σ`, `|x|, |y| ≤ Q`.
-/

namespace MIPRE.SAT

open Cost

/-! ## Succinctly described 3SAT formulas -/

/-- The input bits presenting a clause to a describer on `3m + 3` inputs: the three `m`-bit
indices, then the three signs. -/
def clauseInput (m : ℕ) (c : Clause3 (Fin (2 ^ m))) : List Bool :=
  bitsOfNat m c.l₁.var ++ bitsOfNat m c.l₂.var ++ bitsOfNat m c.l₃.var ++
    [c.l₁.pos, c.l₂.pos, c.l₃.pos]

@[simp] theorem length_clauseInput (m : ℕ) (c : Clause3 (Fin (2 ^ m))) :
    (clauseInput m c).length = 3 * m + 3 := by
  simp [clauseInput]; omega

/-- The 3SAT formula on `2^m` variables that `C` succinctly describes: the clauses `C`
accepts (`def:succinct-formulas`). -/
def Circuit.formula3 (C : Circuit) (m : ℕ) : Cnf3 (Fin (2 ^ m)) :=
  {c | C.evalBits (clauseInput m c) = true}

/-! ## Tape encodings of answers -/

/-- The two-bit encoding of a tape cell: `0 ↦ 00`, `1 ↦ 01`, blank `↦ 10` (the boundary
symbol of the tableau is `11`). -/
def cellBits : Option Bool → Bool × Bool
  | some false => (false, false)
  | some true => (false, true)
  | none => (true, false)

/-- The bits of a tape holding `s` followed by blanks: position `p` is bit `p % 2` of cell
`p / 2`. -/
def tapeBits (s : Cost.BitStr) (p : ℕ) : Bool :=
  if p % 2 = 0 then (cellBits s[p / 2]?).1 else (cellBits s[p / 2]?).2

/-! ## Deciders accepting within a cost -/

/-- `𝒟` accepts `(n, x, y, a, b)` within cost `T`. -/
def _root_.MIPRE.Decider.AcceptsWithin (D : Decider) (n : ℕ) (x y a b : Cost.BitStr) (T : ℕ) :
    Prop :=
  ∃ t ≤ T, D.prog.Runs (encode (n, x, y, a, b)) (encode true) t

theorem _root_.MIPRE.Decider.AcceptsWithin.accepts {D : Decider} {n : ℕ} {x y a b : Cost.BitStr}
    {T : ℕ} (h : D.AcceptsWithin n x y a b T) : D.Accepts n x y a b :=
  let ⟨t, _, h⟩ := h
  ⟨t, h⟩

/-! ## The theorem -/

/-- The input of the describer: `((𝒟, n, T, Q, σ), x, y)`. -/
abbrev DescInput : Type := (Prog × ℕ × ℕ × ℕ × ℕ) × Cost.BitStr × Cost.BitStr

/-- The validity hypotheses of the paper's proposition: `max{Q, 2⌈log n⌉} ≤ T`, `|𝒟| ≤ σ`
and `|x|, |y| ≤ Q`. -/
structure Valid (D : Prog) (n T Q σ : ℕ) (x y : Cost.BitStr) : Prop where
  q_le : Q ≤ T
  logn_le : 2 * Nat.size n ≤ T
  size_le : esize D ≤ σ
  x_le : x.length ≤ Q
  y_le : y.length ≤ Q

/-- A satisfying assignment of a formula on `2^m ≥ 4T` variables extending the answer blocks
`a, b ∈ {0,1}^{2T}` on the first `4T` variables. -/
def ExtendsAnswers {m T : ℕ} (h : 4 * T ≤ 2 ^ m) (φ : Cnf3 (Fin (2 ^ m)))
    (a b : Fin (2 * T) → Bool) : Prop :=
  ∃ w : Fin (2 ^ m) → Bool, (∀ j : Fin (2 * T), w ⟨j, by omega⟩ = a j) ∧
    (∀ j : Fin (2 * T), w ⟨2 * T + j, by omega⟩ = b j) ∧ φ.Sat w

/-- `a` is the tape encoding of a string of length at most `T` on which, together with the
string encoded by `b`, the decider accepts within cost `T`: the right-hand side of item 1. -/
def EncodesAccepted (D : Decider) (n : ℕ) (x y : Cost.BitStr) (T : ℕ)
    (a b : Fin (2 * T) → Bool) : Prop :=
  ∃ ap bp : Cost.BitStr, ap.length ≤ T ∧ bp.length ≤ T ∧ (∀ j : Fin (2 * T), a j = tapeBits ap j) ∧
    (∀ j : Fin (2 * T), b j = tapeBits bp j) ∧ D.AcceptsWithin n x y ap bp T

/-- **Explicit succinct Cook–Levin** (blueprint `thm:succinct-sat`; `prop:standard-succinct-sat`).
An instance of this structure is the theorem. -/
structure SuccinctCookLevin where
  /-- The variable-count exponent `m(T, σ)`. -/
  m : ℕ → ℕ → ℕ
  /-- The gate bound `s(n, T, Q, σ)`. -/
  s : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The algorithm: the describer circuit from `((𝒟, n, T, Q, σ), x, y)`, in polynomial
  time (item 4). -/
  describe : PolyTimeFun DescInput Circuit
  /-- Item 5: `m` in polynomial time from `(T, σ)`. -/
  mProg : PolyTimeFun (ℕ × ℕ) ℕ
  mProg_eq : ∀ T σ, mProg (T, σ) = m T σ
  /-- Item 5: `s` in polynomial time from `(n, T, Q, σ)`. -/
  sProg : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) ℕ
  sProg_eq : ∀ n T Q σ, sProg (n, T, Q, σ) = s n T Q σ
  /-- Item 2: `m = O(log T + log σ)`. -/
  m_le : ∃ c, ∀ T σ, m T σ ≤ c * (Nat.size T + Nat.size σ + 1)
  /-- Item 2: `2^m ≥ 4T`. -/
  four_mul_le : ∀ T σ, 4 * T ≤ 2 ^ m T σ
  /-- Item 3: `s = poly(log n, log T, Q, σ)`. -/
  s_le : ∃ P : Polynomial ℕ, ∀ n T Q σ, s n T Q σ ≤ P.eval (Nat.size n + Nat.size T + Q + σ)
  /-- The describer has `3m + 3` inputs. -/
  inputs_eq : ∀ D n T Q σ x y, (describe ((D, n, T, Q, σ), x, y)).inputs = 3 * m T σ + 3
  /-- The describer is a well-formed circuit (fan-out at most two, terminal output). -/
  wellFormed : ∀ inp, (describe inp).WellFormed
  /-- Item 3: at most `s` gates on valid inputs. -/
  size_le : ∀ D n T Q σ x y, Valid D n T Q σ x y →
    (describe ((D, n, T, Q, σ), x, y)).size ≤ s n T Q σ
  /-- Item 1: the described formula has a satisfying assignment extending `a, b` on its first
  `4T` variables iff `a, b` encode strings of length at most `T` that `𝒟` accepts within
  cost `T`. -/
  accepts_iff : ∀ (D : Decider) n T Q σ x y, Valid D.prog n T Q σ x y →
    ∀ a b : Fin (2 * T) → Bool,
      ExtendsAnswers (four_mul_le T σ) ((describe ((D.prog, n, T, Q, σ), x, y)).formula3 (m T σ))
        a b ↔ EncodesAccepted D n x y T a b

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.Decoupled -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Succinct decoupled 5SAT descriptions of deciders: the statement

`MIPRE.SAT.DecoupledDescriber` is blueprint `lem:decoupled-5sat` — the paper's
`prop:explicit-succinct-deciders` (`answer_reduction.tex`, `sec:succinct-deciders`) — the
first consumer of `SuccinctCookLevin` and the form in which answer reduction's PCP reads the
decider: a circuit with two inputs of length `ℓ₀` (indexing the answer blocks `a`, `b`), three
of length `r₀` (indexing three separate assignments) and five signs, describing a decoupled
5SAT formula (`Circuit.formula5`) such that `a, b` extend to a satisfying five-tuple iff they
encode strings of length at most `T` the decider accepts within cost `T`
(`Circuit.DescribesDecider`), with `ℓ₀ = ⌈log 2T⌉`, `r₀ = O(log T + log σ)`, at most
`s₀ = poly(log T, log n, Q, σ)` gates, in polynomial time, the parameters computable in
polynomial time from the parameters' bit lengths. Stated here, before anything is proved, so
that the statement of `thm:succinct-sat` is validated by its consumer
(`planning/succinct-cook-levin.md`, S0).
-/

namespace MIPRE.SAT

open Cost

/-- The input bits presenting a decoupled clause to a describer with two `ℓ`-bit and three
`r`-bit index inputs, then the five signs. -/
def clauseInput5 (ℓ r : ℕ)
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    List Bool :=
  bitsOfNat ℓ c.l₁.var ++ bitsOfNat ℓ c.l₂.var ++ bitsOfNat r c.l₃.var ++ bitsOfNat r c.l₄.var ++
    bitsOfNat r c.l₅.var ++ [c.l₁.pos, c.l₂.pos, c.l₃.pos, c.l₄.pos, c.l₅.pos]

@[simp] theorem length_clauseInput5 (ℓ r : ℕ)
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    (clauseInput5 ℓ r c).length = 2 * ℓ + 3 * r + 5 := by
  simp [clauseInput5]; omega

/-- The decoupled 5SAT formula, on two blocks of `2^ℓ` and three of `2^r` variables, that
`C` succinctly describes. -/
def Circuit.formula5 (C : Circuit) (ℓ r : ℕ) :
    Cnf5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r)) :=
  {c | C.evalBits (clauseInput5 ℓ r c) = true}

/-- `C` **succinctly describes the decider `𝒟`** on `n, x, y` and time `T`: for all answer
blocks `a, b ∈ {0,1}^{2^ℓ}`, some three assignments complete them to a satisfying tuple of
the described formula iff `a, b` are the tape encodings of strings of length at most `T` on
which `𝒟` accepts within cost `T`. -/
def Circuit.DescribesDecider (C : Circuit) (ℓ r : ℕ) (D : Decider) (n : ℕ)
    (x y : Cost.BitStr) (T : ℕ) : Prop :=
  ∀ a b : Fin (2 ^ ℓ) → Bool,
    (∃ w₁ w₂ w₃ : Fin (2 ^ r) → Bool, (C.formula5 ℓ r).Sat a b w₁ w₂ w₃) ↔
      ∃ ap bp : Cost.BitStr, ap.length ≤ T ∧ bp.length ≤ T ∧
        (∀ j : Fin (2 ^ ℓ), a j = tapeBits ap j) ∧ (∀ j : Fin (2 ^ ℓ), b j = tapeBits bp j) ∧
        D.AcceptsWithin n x y ap bp T

/-- **Explicit succinct decoupled descriptions of deciders** (blueprint `lem:decoupled-5sat`;
`prop:explicit-succinct-deciders`). An instance of this structure is the lemma. -/
structure DecoupledDescriber where
  /-- `ℓ₀(T)`, the index length of the answer blocks. -/
  ℓ₀ : ℕ → ℕ
  /-- `r₀(T, σ)`, the index length of the three auxiliary blocks. -/
  r₀ : ℕ → ℕ → ℕ
  /-- `s₀(n, T, Q, σ)`, the gate bound. -/
  s₀ : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The algorithm, in polynomial time. -/
  describe : PolyTimeFun DescInput Circuit
  /-- The parameters, in polynomial time from `(n, T, Q, σ)`. -/
  params : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ)
  params_eq : ∀ n T Q σ, params (n, T, Q, σ) = (ℓ₀ T, r₀ T σ, s₀ n T Q σ)
  /-- `ℓ₀ = ⌈log 2T⌉`: `2T ≤ 2^{ℓ₀} < 4T` for `T ≥ 1`. -/
  ℓ₀_spec : ∀ T, 1 ≤ T → 2 * T ≤ 2 ^ ℓ₀ T ∧ 2 ^ ℓ₀ T < 4 * T
  /-- `r₀ = O(log T + log σ)`. -/
  r₀_le : ∃ c, ∀ T σ, r₀ T σ ≤ c * (Nat.size T + Nat.size σ + 1)
  /-- `s₀ = poly(log n, log T, Q, σ)`. -/
  s₀_le : ∃ P : Polynomial ℕ, ∀ n T Q σ, s₀ n T Q σ ≤ P.eval (Nat.size n + Nat.size T + Q + σ)
  /-- The describer has `2ℓ₀ + 3r₀ + 5` inputs. -/
  inputs_eq : ∀ D n T Q σ x y,
    (describe ((D, n, T, Q, σ), x, y)).inputs = 2 * ℓ₀ T + 3 * r₀ T σ + 5
  /-- The describer is a well-formed circuit. -/
  wellFormed : ∀ inp, (describe inp).WellFormed
  /-- At most `s₀` gates on valid inputs. -/
  size_le : ∀ D n T Q σ x y, Valid D n T Q σ x y →
    (describe ((D, n, T, Q, σ), x, y)).size ≤ s₀ n T Q σ
  /-- The describer describes the decider. -/
  describes : ∀ (D : Decider) n T Q σ x y, Valid D.prog n T Q σ x y →
    (describe ((D.prog, n, T, Q, σ), x, y)).DescribesDecider (ℓ₀ T) (r₀ T σ) D n x y T

end MIPRE.SAT

end

/- MIPRE.Foundations.CL.DetypingLaw -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The joint law of detyped questions

On an ordered edge the graph view depends only on the player's own type.
Conditioning on the valid-edge event gives the uniform ordered-edge law and
one shared uniform content seed, exactly as in `types.tex`, `def:detyped-CL`.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- The fixed valid graph question of one type, independent of the neighboring type. -/
def view (E : T → T → Prop) [DecidableRel E] (w : Bool) (u : T) : Graph.Coord T → ZMod 2 :=
  fun p => if p.1 = w then Graph.encode E u p.2 else if p = (!w, (true, u)) then 1 else 0

/-- Every valid local sample is exactly the fixed graph question of its selected type. -/
theorem graph_output_of_select (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) {u : T} (h : select E w g = some u) :
    (Graph.presentation E w).eval g = view E w u := by
  obtain ⟨hu, hbit⟩ := (select_eq_some_iff E w g u).mp h
  have hd := (Graph.decode_eq_some_iff E _ u).mpr hu
  rw [Graph.presentation_eval]
  unfold Graph.mask
  rw [hd]
  funext ⟨b, q⟩
  by_cases hb : b = w
  · subst b
    simpa [view] using congrFun hu q
  · simp only [Pi.add_apply, proj_apply, Graph.mem_own, hb, if_false,
      Finset.mem_singleton, zero_add, view]
    split_ifs with he
    · rw [he]
      exact hbit
    · rfl

/-- On an adjacent seed the two players select exactly its two endpoint types. -/
theorem select_pairSeed (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (w : Bool) (uv : T × T) (huv : E uv.1 uv.2) :
    select E w (Graph.pairSeed E uv) = some (if w then uv.2 else uv.1) := by
  apply (select_eq_some_iff _ _ _ _).mpr
  cases w <;> constructor
  · rfl
  · simp [Graph.pairSeed, Graph.encode, hE _ _ huv]
  · rfl
  · simp [Graph.pairSeed, Graph.encode, huv]

/-- On valid seeds the detyped question retains precisely the selected type's content. -/
theorem presentation_eval_valid {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (g : Graph.Coord T → ZMod 2) (v : ι → ZMod 2) {u : T}
    (hu : select E w g = some u) :
    (presentation E w P).eval (Sum.elim g v) = Sum.elim (view E w u) ((P u).eval v) := by
  rw [presentation_eval E w P hP hℓ]
  change Sum.elim ((Graph.presentation E w).eval g) ((selected P (select E w g)).eval v) = _
  rw [graph_output_of_select E w g hu, hu]
  rfl

/-- On invalid local seeds the entire content output is zero. -/
theorem presentation_eval_invalid {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (g : Graph.Coord T → ZMod 2) (v : ι → ZMod 2) (hg : ¬Graph.localValid E w g) :
    (presentation E w P).eval (Sum.elim g v) = Sum.elim ((Graph.presentation E w).eval g) 0 := by
  rw [presentation_eval E w P hP hℓ]
  change Sum.elim ((Graph.presentation E w).eval g) ((selected P (select E w g)).eval v) = _
  rw [(select_eq_none_iff E w g).mpr hg]
  simp [selected]

/-- The joint valid-seed sum is exactly the typed edge-and-common-seed sum.
In particular, no independence of the two content outputs is asserted or needed. -/
theorem sum_valid_questions {ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (f : (Coord T ι → ZMod 2) → (Coord T ι → ZMod 2) → M) :
    ∑ g ∈ Graph.validSeeds E, ∑ v : ι → ZMod 2,
      f ((presentation E false (P false)).eval (Sum.elim g v))
        ((presentation E true (P true)).eval (Sum.elim g v)) =
    ∑ uv ∈ Graph.edges E, ∑ v : ι → ZMod 2,
      f (Sum.elim (view E false uv.1) ((P false uv.1).eval v))
        (Sum.elim (view E true uv.2) ((P true uv.2).eval v)) := by
  rw [Graph.sum_validSeeds]
  apply Finset.sum_congr rfl
  intro uv huv
  have he : E uv.1 uv.2 := (Finset.mem_filter.mp huv).2
  apply Finset.sum_congr rfl
  intro v _
  rw [presentation_eval_valid E false (P false) (hP false) hℓ _ v
      (select_pairSeed E hE false uv he),
    presentation_eval_valid E true (P true) (hP true) hℓ _ v
      (select_pairSeed E hE true uv he)]
  rfl

/-- The conditional joint law is the uniform ordered-edge law with a shared uniform seed. -/
theorem conditional_average {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (f : (Coord T ι → ZMod 2) → (Coord T ι → ZMod 2) → ℝ) :
    (∑ g ∈ Graph.validSeeds E, ∑ v : ι → ZMod 2,
      f ((presentation E false (P false)).eval (Sum.elim g v))
        ((presentation E true (P true)).eval (Sum.elim g v))) /
      ((Graph.validSeeds E).card * Fintype.card (ι → ZMod 2)) =
    (∑ uv ∈ Graph.edges E, ∑ v : ι → ZMod 2,
      f (Sum.elim (view E false uv.1) ((P false uv.1).eval v))
        (Sum.elim (view E true uv.2) ((P true uv.2).eval v))) /
      ((Graph.edges E).card * Fintype.card (ι → ZMod 2)) := by
  rw [sum_valid_questions E hE P hP hℓ, Graph.card_validSeeds]

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.SAT.Tseitin -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The circuit-to-3SAT reduction

`Circuit.tseitin C inp gv` is the 3SAT formula of a circuit `C` on variables `inp i` for its
inputs and `gv g` for its gates (`lem:circuit-to-sat-reduction`, `lem:tseitin` with the
output-wire conjunct of the F7.2 erratum): for every gate the clauses saying that its
variable is the gate's function of its arguments' variables, and the unit clause on the
output gate. `tseitin_values`: a satisfying assignment carries the gate values. The tableau of the Cook–Levin theorem is
this reduction applied to the local check circuit at every window
(`planning/succinct-cook-levin.md`, S1).
-/

namespace MIPRE.SAT

variable {V : Type*}

/-- A clause from three literals. -/
def cl (a b c : Lit V) : Clause3 V := ⟨a, b, c⟩

/-- The consistency clauses of a gate whose variable is `y`, over the input variables `inp`
and the gate variables `gv`. -/
def gateClauses (inp gv : ℕ → V) (y : V) : Gate → List (Clause3 V)
  | .input i => [cl ⟨inp i, false⟩ ⟨y, true⟩ ⟨y, true⟩, cl ⟨inp i, true⟩ ⟨y, false⟩ ⟨y, false⟩]
  | .const b => [cl ⟨y, b⟩ ⟨y, b⟩ ⟨y, b⟩]
  | .and u v =>
    [cl ⟨gv u, false⟩ ⟨gv v, false⟩ ⟨y, true⟩, cl ⟨gv u, true⟩ ⟨gv v, true⟩ ⟨y, false⟩,
      cl ⟨gv u, true⟩ ⟨gv v, false⟩ ⟨y, false⟩, cl ⟨gv u, false⟩ ⟨gv v, true⟩ ⟨y, false⟩]
  | .or u v =>
    [cl ⟨gv u, true⟩ ⟨gv v, true⟩ ⟨y, false⟩, cl ⟨gv u, false⟩ ⟨gv v, false⟩ ⟨y, true⟩,
      cl ⟨gv u, false⟩ ⟨gv v, true⟩ ⟨y, true⟩, cl ⟨gv u, true⟩ ⟨gv v, false⟩ ⟨y, true⟩]
  | .not u => [cl ⟨gv u, true⟩ ⟨y, true⟩ ⟨y, true⟩, cl ⟨gv u, false⟩ ⟨y, false⟩ ⟨y, false⟩]

/-- The clauses of a gate hold iff its variable carries the gate's value, when the argument
variables carry the argument values. -/
theorem gateClauses_iff (inp gv : ℕ → V) (y : V) (g : Gate) (w : V → Bool) (vals : List Bool)
    (hv : ∀ u ∈ g.refs, vals.getD u false = w (gv u)) :
    (∀ c ∈ gateClauses inp gv y g, c.eval w = true) ↔ w y = g.eval (fun i => w (inp i)) vals := by
  cases g with
  | input i =>
    simp only [gateClauses, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, Clause3.eval, cl, Lit.eval, Gate.eval]
    cases w y <;> cases w (inp i) <;> simp
  | const b =>
    simp only [gateClauses, List.mem_singleton, forall_eq, Clause3.eval, cl, Lit.eval, Gate.eval]
    cases w y <;> cases b <;> simp
  | and u v =>
    have hu := hv u (by simp [Gate.refs])
    have hv' := hv v (by simp [Gate.refs])
    simp only [gateClauses, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, Clause3.eval, cl, Lit.eval, Gate.eval, hu, hv']
    cases w y <;> cases w (gv u) <;> cases w (gv v) <;> simp
  | or u v =>
    have hu := hv u (by simp [Gate.refs])
    have hv' := hv v (by simp [Gate.refs])
    simp only [gateClauses, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, Clause3.eval, cl, Lit.eval, Gate.eval, hu, hv']
    cases w y <;> cases w (gv u) <;> cases w (gv v) <;> simp
  | not u =>
    have hu := hv u (by simp [Gate.refs])
    simp only [gateClauses, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, Clause3.eval, cl, Lit.eval, Gate.eval, hu]
    cases w y <;> cases w (gv u) <;> simp

namespace Circuit

/-- The circuit-to-3SAT formula of `C`: the consistency clauses of every gate, and the unit
clause on the output gate. -/
def tseitin (C : Circuit) (inp gv : ℕ → V) : Cnf3 V :=
  {c | ∃ g : Fin C.gates.length, c ∈ gateClauses inp gv (gv g) C.gates[g]} ∪
    {cl ⟨gv (C.gates.length - 1), true⟩ ⟨gv (C.gates.length - 1), true⟩
      ⟨gv (C.gates.length - 1), true⟩}

/-- Every gate reads only earlier gates. -/
def RefsLt (C : Circuit) : Prop :=
  ∀ (k : ℕ) (h : k < C.gates.length), ∀ u ∈ C.gates[k].refs, u < k

theorem WellFormed.refsLt {C : Circuit} (h : C.WellFormed) : C.RefsLt := h.refs_lt

/-- A satisfying assignment of the gate clauses carries the gate values. -/
theorem tseitin_values (C : Circuit) (hC : C.RefsLt) (inp gv : ℕ → V) (w : V → Bool)
    (hSat : ∀ c ∈ C.tseitin inp gv, c.eval w = true) :
    ∀ g < C.gates.length, w (gv g) = C.valueAt (fun i => w (inp i)) g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    rw [valueAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    rw [← gateClauses_iff inp gv (gv g) C.gates[g] w _ ?_]
    · intro c hc
      exact hSat c (Or.inl ⟨⟨g, hg⟩, hc⟩)
    · intro u hu
      have hlt := hC g hg u hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some]
      simp only [List.getElem_ofFn]
      exact (ih u hlt (by omega)).symm

/-- Every input gate reads an existing input. -/
def InputsLt (C : Circuit) : Prop := ∀ i, Gate.input i ∈ C.gates → i < C.inputs

theorem WellFormed.inputsLt {C : Circuit} (h : C.WellFormed) : C.InputsLt := h.inputs_lt

/-- The gate values depend only on the inputs the circuit reads. -/
theorem valueAt_congr (C : Circuit) (hin : C.InputsLt) (x x' : ℕ → Bool)
    (hx : ∀ i < C.inputs, x i = x' i) : ∀ g, C.valueAt x g = C.valueAt x' g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rw [valueAt_eq, valueAt_eq]
    have hl : (List.ofFn fun k : Fin g => C.valueAt x k) = List.ofFn fun k : Fin g => C.valueAt x' k := by
      congr 1
      funext k
      exact ih k k.isLt
    rw [hl]
    by_cases hg : g < C.gates.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
      cases hgate : C.gates[g] with
      | input i =>
        simp only [Gate.eval]
        exact hx i (hin i (hgate ▸ List.getElem_mem hg))
      | const b => rfl
      | and u v => rfl
      | or u v => rfl
      | not u => rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl

theorem eval_congr (C : Circuit) (hin : C.InputsLt) (x x' : ℕ → Bool)
    (hx : ∀ i < C.inputs, x i = x' i) : C.eval x = C.eval x' := by
  unfold eval
  split_ifs
  · rfl
  · exact valueAt_congr C hin x x' hx _

/-- Soundness: a satisfying assignment of the formula agreeing with `x` on the inputs
witnesses `C(x) = 1`. -/
theorem eval_of_tseitin_sat (C : Circuit) (hC : C.RefsLt) (hin : C.InputsLt) (hne : C.gates ≠ [])
    (inp gv : ℕ → V) (x : ℕ → Bool) (w : V → Bool) (hx : ∀ i < C.inputs, w (inp i) = x i)
    (hSat : (C.tseitin inp gv).Sat w) : C.eval x = true := by
  have hout := hSat _ (Or.inr rfl)
  simp only [Clause3.eval, cl, Lit.eval, ite_true, Bool.or_self] at hout
  have hlen : 0 < C.gates.length := List.length_pos_iff.mpr hne
  have := tseitin_values C hC inp gv w hSat (C.gates.length - 1) (by omega)
  rw [eval_congr C hin x (fun i => w (inp i)) (fun i hi => (hx i hi).symm)]
  simp only [eval, hne, ite_false]
  rw [← this, hout]

/-- Completeness, for a given assignment: one that carries the gate values on the gate
variables satisfies the formula when the circuit accepts the bits it reads on the inputs. -/
theorem tseitin_sat_of_values (C : Circuit) (hC : C.RefsLt) (inp gv : ℕ → V) (w : V → Bool)
    (hwg : ∀ g < C.gates.length, w (gv g) = C.valueAt (fun i => w (inp i)) g)
    (hx : C.eval (fun i => w (inp i)) = true) : (C.tseitin inp gv).Sat w := by
  intro c hc
  rcases hc with ⟨g, hg⟩ | rfl
  · refine (gateClauses_iff inp gv (gv g) C.gates[g] w
      (List.ofFn fun k : Fin g => C.valueAt (fun i => w (inp i)) k) ?_).mpr ?_ c hg
    · intro u hu
      have hlt := hC g g.isLt u hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some,
        List.getElem_ofFn, hwg u (by omega)]
    · rw [hwg g g.isLt, valueAt_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem g.isLt, Option.getD_some]
      rfl
  · have hne : C.gates ≠ [] := by
      intro h
      simp [eval, h] at hx
    have hlen : 0 < C.gates.length := List.length_pos_iff.mpr hne
    simp only [Clause3.eval, cl, Lit.eval, ite_true, Bool.or_self]
    rw [hwg (C.gates.length - 1) (by omega)]
    simpa [eval, hne] using hx

end Circuit

end MIPRE.SAT

end

/- MIPRE.Foundations.CL.ProductSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The product of a typed sampler and a directly answered one: the presentations

The answer-reduced sampler (`sec:ar-verifier`, `ld_compiler.tex`) is the direct sum of the
oracularized sampler, whose queries are answered by a program, and the downsized PCP sampler,
whose queries a polynomial-time function answers outright. This file is the CL half of that
construction, for any two families of presentations on `𝔽₂^a` and `𝔽₂^b`:

* `prodCL L P Q` pads both to `L` levels and puts them side by side on `𝔽₂^{a + b}`, the first
  `a` coordinates for `P`;
* its three queries, in bits, are the two halves' queries concatenated (`toBits_eval_truncate_prodCL`,
  `toBits_mapOfPrefix_prodCL`, `indicatorBits_factorOfPrefix_prodCL`);
* beyond a presentation's own level its marginal is its full evaluation, its stage map zero and its
  factor space empty (`eval_truncate_of_le`, `mapOfPrefix_of_le`, `factorOfPrefix_of_le`).
-/

noncomputable section

namespace MIPRE.CL

open Finset Cost

namespace CLFun

variable {F : Type*} [Semiring F] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-! ## Beyond the level -/

theorem eval_truncate_of_le {ℓ : ℕ} (P : CLFun F ι ℓ) {j : ℕ} (h : ℓ ≤ j)
    (x : ι → F) : (P.truncate j).eval x = P.eval x := by
  induction P generalizing j x with
  | zero => simp [eval_truncate_zero]
  | cons S L next ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [truncate_succ_cons, eval_cons]
    rw [ih _ (Nat.le_of_succ_le_succ h)]

theorem mapOfPrefix_of_le {ℓ : ℕ} (P : CLFun F ι ℓ) {k : ℕ} (h : ℓ ≤ k) (u : ι → F) :
    P.mapOfPrefix k u = 0 := by
  induction P generalizing k u with
  | zero => rfl
  | cons S L next ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih _ (Nat.le_of_succ_le_succ h) _

theorem factorOfPrefix_of_le {ℓ : ℕ} (P : CLFun F ι ℓ) {k : ℕ} (h : ℓ ≤ k) (u : ι → F) :
    P.factorOfPrefix k u = ∅ := by
  induction P generalizing k u with
  | zero => rfl
  | cons S L next ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih _ (Nat.le_of_succ_le_succ h) _

end CLFun

/-! ## Splitting vectors of `𝔽₂^{a + b}` -/

variable {a b : ℕ}

/-- The first `a` coordinates. -/
def leftPart (x : Fin (a + b) → 𝔽₂) : Fin a → 𝔽₂ := fun i => x (Fin.castAdd b i)

/-- The last `b` coordinates. -/
def rightPart (x : Fin (a + b) → 𝔽₂) : Fin b → 𝔽₂ := fun i => x (Fin.natAdd a i)

@[simp] theorem leftPart_append (v : Fin a → 𝔽₂) (w : Fin b → 𝔽₂) :
    leftPart (Fin.append v w) = v := by
  funext i; simp [leftPart]

@[simp] theorem rightPart_append (v : Fin a → 𝔽₂) (w : Fin b → 𝔽₂) :
    rightPart (Fin.append v w) = w := by
  funext i; simp [rightPart]

theorem toBits_append (v : Fin a → 𝔽₂) (w : Fin b → 𝔽₂) :
    toBits (Fin.append v w) = toBits v ++ toBits w := by
  simp only [toBits, List.ofFn_add, Fin.append_right]
  congr 2
  funext i
  rw [show Fin.castLE (Nat.le_add_right a b) i = Fin.castAdd b i from rfl, Fin.append_left]

theorem toBits_eq_append (x : Fin (a + b) → 𝔽₂) :
    toBits x = toBits (leftPart x) ++ toBits (rightPart x) := by
  simp only [toBits, List.ofFn_add, leftPart, rightPart]
  rfl

theorem indicatorBits_eq_append (S : Finset (Fin (a + b))) :
    indicatorBits S = indicatorBits (S.preimage (Fin.castAdd b) (Fin.castAdd_injective _ _).injOn)
      ++ indicatorBits (S.preimage (Fin.natAdd a) (Fin.natAdd_injective _ _).injOn) := by
  simp only [indicatorBits, List.ofFn_add, Finset.mem_preimage]
  rfl

theorem leftPart_ofBits (l : BitStr) :
    leftPart (ofBits (a + b) l) = ofBits a (l.take a) := by
  funext i
  simp only [leftPart, ofBits, Fin.val_castAdd, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt i.isLt]

theorem rightPart_ofBits (l : BitStr) :
    rightPart (ofBits (a + b) l) = ofBits b (l.drop a) := by
  funext i
  simp only [rightPart, ofBits, Fin.val_natAdd, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem take_toBits (x : Fin (a + b) → 𝔽₂) : (toBits x).take a = toBits (leftPart x) := by
  rw [toBits_eq_append, List.take_left' (length_toBits _)]

theorem drop_toBits (x : Fin (a + b) → 𝔽₂) : (toBits x).drop a = toBits (rightPart x) := by
  rw [toBits_eq_append, List.drop_left' (length_toBits _)]

/-! ## The product presentation -/

namespace CLFun

variable {ℓa ℓb : ℕ}

/-- `P` and `Q` padded to `L` levels, side by side on `𝔽₂^{a + b}`: `P` on the first `a`
coordinates. -/
def prodCL (L : ℕ) (P : CLFun 𝔽₂ (Fin a) ℓa) (Q : CLFun 𝔽₂ (Fin b) ℓb) (ha : ℓa ≤ L)
    (hb : ℓb ≤ L) : CLFun 𝔽₂ (Fin (a + b)) L :=
  ((P.liftTo univ L ha).prod (Q.liftTo univ L hb)).reindex finSumFinEquiv

variable (L : ℕ) {P : CLFun 𝔽₂ (Fin a) ℓa} {Q : CLFun 𝔽₂ (Fin b) ℓb} (hP : P.ExactlyOn univ)
  (hQ : Q.ExactlyOn univ) (ha : ℓa ≤ L) (hb : ℓb ≤ L)

include hP hQ in
theorem ExactlyOn.prodCL : (prodCL L P Q ha hb).ExactlyOn univ := by
  have h := (ExactlyOn.prod (hP.liftTo L ha) (hQ.liftTo L hb)).reindex finSumFinEquiv
  rwa [Finset.map_univ_equiv] at h

theorem sumElim_reindex (v : Fin a → 𝔽₂) (w : Fin b → 𝔽₂) :
    reindexEquiv finSumFinEquiv (Sum.elim v w) = Fin.append v w := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem split_symm (x : Fin (a + b) → 𝔽₂) :
    (reindexEquiv finSumFinEquiv).symm x = Sum.elim (leftPart x) (rightPart x) := by
  funext p
  rcases p with i | i <;> rfl

include hP hQ in
theorem eval_truncate_prodCL (j : ℕ) (x : Fin (a + b) → 𝔽₂) :
    ((prodCL L P Q ha hb).truncate j).eval x
      = Fin.append ((P.truncate j).eval (leftPart x)) ((Q.truncate j).eval (rightPart x)) := by
  rw [prodCL, truncate_reindex, eval_reindex', eval_truncate_prod _ _ (hP.liftTo L ha)
    (hQ.liftTo L hb), ← sumElim_reindex, split_symm]
  simp only [Sum.elim_inl, Sum.elim_inr, eval_truncate_liftTo]

include hP hQ in
theorem toBits_eval_truncate_prodCL (j : ℕ) (x : Fin (a + b) → 𝔽₂) :
    toBits (((prodCL L P Q ha hb).truncate j).eval x)
      = toBits ((P.truncate j).eval (leftPart x)) ++ toBits ((Q.truncate j).eval (rightPart x)) := by
  rw [eval_truncate_prodCL L hP hQ, toBits_append]

include hP hQ in
theorem mapOfPrefix_prodCL (k : ℕ) (u y : Fin (a + b) → 𝔽₂) :
    (prodCL L P Q ha hb).mapOfPrefix k u y
      = Fin.append (P.mapOfPrefix k (leftPart u) (leftPart y))
          (Q.mapOfPrefix k (rightPart u) (rightPart y)) := by
  have hu : u = reindexEquiv finSumFinEquiv (Sum.elim (leftPart u) (rightPart u)) := by
    rw [← split_symm, LinearEquiv.apply_symm_apply]
  rw [prodCL]
  conv_lhs => rw [hu, mapOfPrefix_reindex]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mapOfPrefix_prod _ _ (hP.liftTo L ha) (hQ.liftTo L hb), split_symm, ← sumElim_reindex]
  simp only [Sum.elim_inl, Sum.elim_inr, mapOfPrefix_liftTo]

include hP hQ in
theorem toBits_mapOfPrefix_prodCL (k : ℕ) (u y : Fin (a + b) → 𝔽₂) :
    toBits ((prodCL L P Q ha hb).mapOfPrefix k u y)
      = toBits (P.mapOfPrefix k (leftPart u) (leftPart y))
          ++ toBits (Q.mapOfPrefix k (rightPart u) (rightPart y)) := by
  rw [mapOfPrefix_prodCL L hP hQ, toBits_append]

include hP hQ in
theorem factorOfPrefix_prodCL (k : ℕ) (u : Fin (a + b) → 𝔽₂) :
    (prodCL L P Q ha hb).factorOfPrefix k u
      = ((P.factorOfPrefix k (leftPart u)).map Function.Embedding.inl ∪
          (Q.factorOfPrefix k (rightPart u)).map Function.Embedding.inr).map
            finSumFinEquiv.toEmbedding := by
  have hu : u = reindexEquiv finSumFinEquiv (Sum.elim (leftPart u) (rightPart u)) := by
    rw [← split_symm, LinearEquiv.apply_symm_apply]
  rw [prodCL]
  conv_lhs => rw [hu, factorOfPrefix_reindex, factorOfPrefix_prod _ _ (hP.liftTo L ha)
    (hQ.liftTo L hb), factorOfPrefix_liftTo hP, factorOfPrefix_liftTo hQ]
  rfl

include hP hQ in
theorem indicatorBits_factorOfPrefix_prodCL (k : ℕ) (u : Fin (a + b) → 𝔽₂) :
    indicatorBits ((prodCL L P Q ha hb).factorOfPrefix k u)
      = indicatorBits (P.factorOfPrefix k (leftPart u))
          ++ indicatorBits (Q.factorOfPrefix k (rightPart u)) := by
  rw [factorOfPrefix_prodCL L hP hQ, indicatorBits_eq_append]
  congr 2
  · ext i
    simp only [Finset.mem_preimage, Finset.mem_map, Finset.mem_union, Equiv.toEmbedding_apply,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    constructor
    · rintro ⟨p, hp, he⟩
      rcases hp with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
      · rw [finSumFinEquiv_apply_left] at he
        rwa [← Fin.castAdd_injective _ _ he]
      · rw [finSumFinEquiv_apply_right] at he
        exact absurd he (Fin.ne_of_val_ne (by simp; omega))
    · intro hi
      exact ⟨.inl i, Or.inl ⟨i, hi, rfl⟩, finSumFinEquiv_apply_left i⟩
  · ext i
    simp only [Finset.mem_preimage, Finset.mem_map, Finset.mem_union, Equiv.toEmbedding_apply,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    constructor
    · rintro ⟨p, hp, he⟩
      rcases hp with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
      · rw [finSumFinEquiv_apply_left] at he
        exact absurd he (Fin.ne_of_val_ne (by simp; omega))
      · rw [finSumFinEquiv_apply_right] at he
        rwa [← Fin.natAdd_injective _ _ he]
    · intro hi
      exact ⟨.inr i, Or.inr ⟨i, hi, rfl⟩, finSumFinEquiv_apply_right i⟩

end CLFun

end MIPRE.CL

end

end

/- MIPRE.Foundations.SAT.InputRouting -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Routing repeated input reads through their preceding copies

`Circuit.WellFormed` bounds gate fan-out, but permits arbitrarily many gates to
read the same external input. For bounded-degree consistency polynomials, the
first such gate reads the external variable and each later one reads the
preceding input gate's variable. This changes neither the variables nor the
Boolean gate values. Each variable supplies at most one of these copy links.
-/

namespace MIPRE.SAT.Circuit

/-- One plus the last gate reading input `i` before gate `k`, or zero if none. -/
def inputOwner (C : Circuit) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => if C.gates.getD k (.const false) = .input i then k + 1 else inputOwner C k i

theorem inputOwner_le (C : Circuit) (k i : ℕ) : C.inputOwner k i ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [inputOwner]; split <;> omega

theorem inputOwner_mono (C : Circuit) (i : ℕ) : Monotone (fun k => C.inputOwner k i) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [inputOwner]
  split
  · have := inputOwner_le C k i; omega
  · exact le_rfl

theorem inputOwner_spec (C : Circuit) (k i : ℕ) (h : C.inputOwner k i ≠ 0) :
    C.gates.getD (C.inputOwner k i - 1) (.const false) = .input i := by
  induction k with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    by_cases hg : C.gates.getD k (.const false) = .input i
    · simp only [inputOwner, if_pos hg, Nat.add_sub_cancel]
      exact hg
    · simp only [inputOwner, if_neg hg] at h ⊢
      exact ih h

theorem inputOwner_after (C : Circuit) {a b i : ℕ} (hab : a < b)
    (ha : C.gates.getD a (.const false) = .input i) : a + 1 ≤ C.inputOwner b i := by
  have h := inputOwner_mono C i (show a + 1 ≤ b by omega)
  change C.inputOwner (a + 1) i ≤ C.inputOwner b i at h
  rw [inputOwner, if_pos ha] at h
  exact h

/-- The input-copy link: external input on the first read, previous gate thereafter. -/
def inputRef (C : Circuit) (k i : ℕ) : ℕ ⊕ ℕ :=
  if C.inputOwner k i = 0 then .inl i else .inr (C.inputOwner k i - 1)

theorem inputRef_ne_of_lt (C : Circuit) {a b i j : ℕ} (hab : a < b)
    (ha : C.gates.getD a (.const false) = .input i)
    (he : C.inputRef a i = C.inputRef b j) : False := by
  by_cases h₁ : C.inputOwner a i = 0 <;> by_cases h₂ : C.inputOwner b j = 0
  · simp only [inputRef, h₁, h₂, if_true, Sum.inl.injEq] at he
    subst j
    have := inputOwner_after C hab ha
    omega
  · simp [inputRef, h₁, h₂] at he
  · simp [inputRef, h₁, h₂] at he
  · simp only [inputRef, h₁, h₂, if_false, Sum.inr.injEq] at he
    have howner : C.inputOwner a i = C.inputOwner b j := by omega
    have hi := inputOwner_spec C a i h₁
    have hj := inputOwner_spec C b j h₂
    rw [howner, hj] at hi
    have hij : i = j := by injection hi with h; exact h.symm
    subst j
    have hl := inputOwner_le C a i
    have hr := inputOwner_after C hab ha
    omega

/-- Each external input or previous input gate is used by at most one copy link. -/
theorem inputRef_injective (C : Circuit) {a b i j : ℕ}
    (ha : C.gates.getD a (.const false) = .input i)
    (hb : C.gates.getD b (.const false) = .input j)
    (he : C.inputRef a i = C.inputRef b j) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (inputRef_ne_of_lt C h ha he)
  · exact h
  · exact False.elim (inputRef_ne_of_lt C h hb he.symm)

/-- A copy link points to an input variable or to a strictly earlier gate. -/
theorem inputRef_cases (C : Circuit) (k i : ℕ) :
    C.inputRef k i = .inl i ∨
      ∃ u < k, C.inputRef k i = .inr u ∧ C.gates.getD u (.const false) = .input i := by
  by_cases h : C.inputOwner k i = 0
  · exact Or.inl (by simp [inputRef, h])
  · refine Or.inr ⟨C.inputOwner k i - 1, ?_, ?_, inputOwner_spec C k i h⟩
    · have := inputOwner_le C k i; omega
    · simp [inputRef, h]

/-- Consistency equations after replacing repeated external reads by copy links. -/
def RoutedConsistent (C : Circuit) (x w : ℕ → Bool) : Prop :=
  ∀ k < C.size, w k = (C.gates.getD k (.const false)).eval
    (fun i => Sum.elim x w (C.inputRef k i)) (List.ofFn fun j : Fin k => w j)

theorem inputRef_value (C : Circuit) (x w : ℕ → Bool) (k i : ℕ)
    (hw : ∀ u < k, w u = C.valueAt x u) : Sum.elim x w (C.inputRef k i) = x i := by
  rcases inputRef_cases C k i with he | ⟨u, hu, he, hg⟩
  · rw [he]; rfl
  · rw [he]
    change w u = x i
    rw [hw u hu, valueAt_eq, hg]
    rfl

/-- Routing imposes exactly the original gate values on all the same variables. -/
theorem routedConsistent_iff (C : Circuit) (x w : ℕ → Bool) :
    C.RoutedConsistent x w ↔ ∀ k < C.size, w k = C.valueAt x k := by
  constructor
  · intro hc k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hw : ∀ u < k, w u = C.valueAt x u := fun u hu => ih u hu (by omega)
      have hi : (fun i => Sum.elim x w (C.inputRef k i)) = x :=
        funext (inputRef_value C x w k · hw)
      have hv : (List.ofFn fun j : Fin k => w j) =
          (List.ofFn fun j : Fin k => C.valueAt x j) := by
        congr 1
        funext j
        exact hw j j.isLt
      rw [hc k hk, hi, hv, valueAt_eq]
  · intro hw k hk
    have hprev : ∀ u < k, w u = C.valueAt x u := fun u hu => hw u (by omega)
    have hi : (fun i => Sum.elim x w (C.inputRef k i)) = x :=
      funext (inputRef_value C x w k · hprev)
    have hv : (List.ofFn fun j : Fin k => w j) =
        (List.ofFn fun j : Fin k => C.valueAt x j) := by
      congr 1
      funext j
      exact hprev j j.isLt
    rw [hi, hv, hw k hk, valueAt_eq]

/-- The routed consistency equations and the output literal characterize
acceptance, using exactly the original input and gate variables. -/
theorem eval_iff_routedConsistent (C : Circuit) (hne : C.gates ≠ []) (x : ℕ → Bool) :
    C.eval x = true ↔ ∃ w, C.RoutedConsistent x w ∧ w (C.size - 1) = true := by
  have hsize : 0 < C.size := List.length_pos_iff.mpr hne
  constructor
  · intro h
    refine ⟨C.valueAt x, (routedConsistent_iff C x _).mpr (by simp), ?_⟩
    simpa [Circuit.eval, hne, size] using h
  · rintro ⟨w, hw, ho⟩
    have hvals := (routedConsistent_iff C x w).mp hw
    rw [hvals _ (by omega)] at ho
    simpa [Circuit.eval, hne, size] using ho

end MIPRE.SAT.Circuit

end


