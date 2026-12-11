-- Prove2me | Definitions.hex_87.hex_ee.Def_ZF209Chunk04_g2r
-- name    : ZF209Chunk04_g2r
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:41:40.917834+00:00
-- url     : https://prove2.me/theorems/87ee5a58-7da8-507d-8a08-9137c942bd75
-- title:
--   ZF209Chunk04_g2r
-- statement:
--   ZF209Chunk04_g2r is the next chunk in the ZF209 development, following the published chunk 03_g2. It continues the first-order logic development importing only the published 03_g2 predecessor (plus Mathlib).

module

public import Definitions.hex_20.hex_87.Def_ZF209Chunk03_g2
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section

section
/-! unit: Foundation.Vorspiel.Fin.Matrix (from Vendor/Foundation/Vorspiel/Fin/Matrix.lean) -/


section

namespace Fin

variable {α : Type*} {k : ℕ}

lemma forall_le_vec_iff_forall_le_forall_vec [LE α]
    {P : (Fin (k + 1) → α) → Prop} {f : Fin (k + 1) → α} :
    (∀ v ≤ f, P v) ↔ ∀ x ≤ f 0, ∀ v ≤ (f ·.succ), P (x :> v) := by
  constructor
  · intro h x hx v hv
    refine h (x :> v) ?_
    intro i; cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hv i
  · intro h v hv
    simpa using h (v 0) (hv 0) (v ·.succ) (hv ·.succ)

lemma forall_vec_iff_forall_forall_vec {P : (Fin (k + 1) → α) → Prop} :
    (∀ v : Fin (k + 1) → α, P v) ↔ ∀ x, ∀ v : Fin k → α, P (x :> v) := by
  constructor
  · intro h x v; exact h _
  · intro h v; simpa using h (v 0) (v ·.succ)

lemma exists_vec_iff_exists_exists_vec {P : (Fin (k + 1) → α) → Prop} :
    (∃ v : Fin (k + 1) → α, P v) ↔ ∃ x, ∃ v : Fin k → α, P (x :> v) := by
  constructor
  · rintro ⟨v, h⟩; exact ⟨v 0, (v ·.succ), by simpa using h⟩
  · rintro ⟨x, v, h⟩; exact ⟨_, h⟩

lemma exists_le_vec_iff_exists_le_exists_vec [LE α]
    {P : (Fin (k + 1) → α) → Prop} {f : Fin (k + 1) → α} :
    (∃ v ≤ f, P v) ↔ ∃ x ≤ f 0, ∃ v ≤ (f ·.succ), P (x :> v) := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w 0, hw 0, (w ·.succ), fun i ↦ hw i.succ, by simpa using h⟩
  · rintro ⟨x, hx, v, hv, h⟩
    refine ⟨x :> v, ?_, h⟩
    intro i; cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hv i

end Fin

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.BinderNotation (from Vendor/Foundation/FirstOrder/Syntax/Classical/BinderNotation.lean) -/


section
set_option autoImplicit true

open Lean Elab PrettyPrinter Delaborator SubExpr


namespace FFL.FirstOrder

namespace Semiformula

variable {L : Language} {ξ : Type*}

/-- `nestFormulae φ(x₁,…,xₙ) ![Ψ₁(x₁,y₁,…,yₘ), …, Ψₙ(xₙ,y₁,…,yₘ)]` is the formula
`∀ x₁, …, xₙ ((Ψ₁(x₁,y₁,…,yₘ) ∧ … ∧ Ψₙ(xₙ,y₁,…,yₘ)) → φ(x₁,…,xₙ))`.

Here, each formula `Ψᵢ` has `m + 1` bound variables, one for expressing a predicate of an `xᵢ`, and
`m` remaining ones. In the resulting formula, the bound variables are the `m` remaining bound
variables, while all of the original `n` bound variables of `φ` get bounded to a `∀` quantifier.

Intuitively, nestFormulae gives `R(f₁(y₁,…,yₘ), …, fₙ(y₁,…,yₘ))`, the result of substituting
functions `f₁, … fₙ` into a relation `R`, using the defining formulae of their graphs
(`xᵢ = fᵢ(y₁,…,yₘ)` iff `Ψᵢ(xᵢ,y₁,…,yₘ)`, and `R(x₁,…,xₙ)` iff `φ(x₁,…,xₙ)`). -/
def nestFormulae (φ : Semiformula L ξ n) (Ψ : Fin n → Semiformula L ξ (m + 1)) :
    Semiformula L ξ m :=
  let σ : Semiformula L ξ (m + n) :=
    (Matrix.conj fun i : Fin n ↦ Rewriting.subst (Ψ i) (#(i.addCast m) :> fun j ↦ #(j.addNat n))) 🡒
      Rewriting.subst φ fun i ↦ #(i.addCast m)
  ∀¹^[n] σ

/-- `nestFormulaeFunc φ(x,x₁,…,xₙ) ![Ψ₁(x₁,y₁,…,yₘ), …, Ψₙ(xₙ,y₁,…,yₘ)]` is the formula
`∀ x₁, …, xₙ ((Ψ₁(x₁,y₁,…,yₘ) ∧ … ∧ Ψₙ(xₙ,y₁,…,yₘ)) → φ(x,x₁,…,xₙ))`.

Here, each formula `Ψᵢ` has `m + 1` bound variables, one for expressing a predicate of an `xᵢ`, and
`m` remaining ones. In the resulting formula, the bound variables are the `m` remaining bound
variables plus `x`, while all of the original bound variables `x₁,…,xₙ` get bounded to a `∀`
quantifier.

Intuitively, nestFormulaeFunc gives `F(f₁(y₁,…,yₘ), …, fₙ(y₁,…,yₘ))`, the result of substituting
functions `f₁, … fₙ` into a function `F`, using the defining formulae of their graphs
(`xᵢ = fᵢ(y₁,…,yₘ)` iff `Ψᵢ(xᵢ,y₁,…,yₘ)`, and `x = F(x₁,…,xₙ)` iff `φ(x,x₁,…,xₙ)`). -/
def nestFormulaeFunc (φ : Semiformula L ξ (n + 1)) (Ψ : Fin n → Semiformula L ξ (m + 1)) :
    Semiformula L ξ (m + 1) :=
  let σ : Semiformula L ξ ((m + 1) + n) :=
    (Matrix.conj fun i : Fin n ↦
        Rewriting.subst (Ψ i) (#(i.addCast m.succ) :> fun j ↦ #(j.succ.addNat n))) 🡒
      Rewriting.subst φ (#((0 : Fin (m + 1)).addNat n) :> fun i ↦ #(i.addCast m.succ))
  ∀¹^[n] σ

variable {M : Type*} [s : Tarski.Structure L M] {f : ξ → M}

lemma eval_nestFormulae {φ : Semiformula L ξ n} {Ψ : Fin n → Semiformula L ξ (m + 1)} :
    Eval e f (φ.nestFormulae Ψ) ↔ ∀ v : Fin n → M, (∀ i, Eval (v i :> e) f (Ψ i)) → Eval v f φ := by
  simp [nestFormulae, Matrix.comp_vecCons', Function.comp_def]

@[simp] lemma eval_nestFormulae₀ {φ : Semiformula L ξ 0} :
    Eval e f (φ.nestFormulae ![]) ↔ Eval ![] f φ := by
  simp [eval_nestFormulae, Matrix.empty_eq]

@[simp] lemma eval_nestFormulae₁ {φ : Semiformula L ξ 1} {ψ : Semiformula L ξ (m + 1)} :
    Eval e f (φ.nestFormulae ![ψ]) ↔ ∀ x : M, Eval (x :> e) f ψ → Eval ![x] f φ := by
  simp [eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq]

@[simp] lemma eval_nestFormulae₂ {φ : Semiformula L ξ 2} {ψ₁ ψ₂ : Semiformula L ξ (m + 1)} :
    Eval e f (φ.nestFormulae ![ψ₁, ψ₂]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → Eval ![x₁, x₂] f φ := by
  suffices
    (∀ x₁ x₂, Eval (x₁ :> e) f ψ₁ → Eval (x₂ :> e) f ψ₂ → Eval ![x₁, x₂] f φ) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → Eval ![x₁, x₂] f φ by
    simpa [eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_two]
  grind

@[simp] lemma eval_nestFormulae₃ {φ : Semiformula L ξ 3} {ψ₁ ψ₂ ψ₃ : Semiformula L ξ (m + 1)} :
    Eval e f (φ.nestFormulae ![ψ₁, ψ₂, ψ₃]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      Eval ![x₁, x₂, x₃] f φ := by
  suffices
    (∀ x₁ x₂ x₃, Eval (x₁ :> e) f ψ₁ → Eval (x₂ :> e) f ψ₂ → Eval (x₃ :> e) f ψ₃ →
      Eval ![x₁, x₂, x₃] f φ) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      Eval ![x₁, x₂, x₃] f φ by
    simpa [eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
  grind

@[simp] lemma eval_nestFormulae₄ {φ : Semiformula L ξ 4} {ψ₁ ψ₂ ψ₃ ψ₄ : Semiformula L ξ (m + 1)} :
    Eval e f (φ.nestFormulae ![ψ₁, ψ₂, ψ₃, ψ₄]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ →
    ∀ x₂, Eval (x₂ :> e) f ψ₂ →
    ∀ x₃, Eval (x₃ :> e) f ψ₃ →
    ∀ x₄, Eval (x₄ :> e) f ψ₄ →
    Eval ![x₁, x₂, x₃, x₄] f φ := by
  suffices
    (∀ x₁ x₂ x₃ x₄,
      Eval (x₁ :> e) f ψ₁ →
      Eval (x₂ :> e) f ψ₂ →
      Eval (x₃ :> e) f ψ₃ →
      Eval (x₄ :> e) f ψ₄ →
      Eval ![x₁, x₂, x₃, x₄] f φ) ↔
    ( ∀ x₁, Eval (x₁ :> e) f ψ₁ →
      ∀ x₂, Eval (x₂ :> e) f ψ₂ →
      ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      ∀ x₄, Eval (x₄ :> e) f ψ₄ →
      Eval ![x₁, x₂, x₃, x₄] f φ) by
    simpa [eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
  grind

lemma eval_nestFormulaeFunc {φ : Semiformula L ξ (n + 1)} {Ψ : Fin n → Semiformula L ξ (m + 1)} :
    Eval (z :> e) f (φ.nestFormulaeFunc Ψ) ↔
    ∀ v : Fin n → M, (∀ i, Eval (v i :> e) f (Ψ i)) → Eval (z :> v) f φ := by
  simp [nestFormulaeFunc, Matrix.comp_vecCons', Function.comp_def]

@[simp] lemma eval_nestFormulaeFunc₀ {φ : Semiformula L ξ 1} :
    Eval (z :> e) f (φ.nestFormulaeFunc ![]) ↔ Eval ![z] f φ := by
  simp [eval_nestFormulaeFunc, Matrix.empty_eq]

@[simp] lemma eval_nestFormulaeFunc₁ {φ : Semiformula L ξ 2} {ψ : Semiformula L ξ (m + 1)} :
    Eval (z :> e) f (φ.nestFormulaeFunc ![ψ]) ↔ ∀ x, Eval (x :> e) f ψ → Eval ![z, x] f φ := by
  simp [eval_nestFormulaeFunc, Matrix.vecForall_iff, Matrix.empty_eq]

@[simp] lemma eval_nestFormulaeFunc₂ {φ : Semiformula L ξ 3} {ψ₁ ψ₂ : Semiformula L ξ (m + 1)} :
    Eval (z :> e) f (φ.nestFormulaeFunc ![ψ₁, ψ₂]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → Eval ![z, x₁, x₂] f φ := by
  suffices
    (∀ x₁ x₂, Eval (x₁ :> e) f ψ₁ → Eval (x₂ :> e) f ψ₂ → Eval ![z, x₁, x₂] f φ) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → Eval ![z, x₁, x₂] f φ by
    simpa [eval_nestFormulaeFunc, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_two]
  grind

@[simp] lemma eval_nestFormulaeFunc₃ {φ : Semiformula L ξ 4} {ψ₁ ψ₂ ψ₃ : Semiformula L ξ (m + 1)} :
    Eval (z :> e) f (φ.nestFormulaeFunc ![ψ₁, ψ₂, ψ₃]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      Eval ![z, x₁, x₂, x₃] f φ := by
  suffices
    (∀ x₁ x₂ x₃, Eval (x₁ :> e) f ψ₁ → Eval (x₂ :> e) f ψ₂ → Eval (x₃ :> e) f ψ₃ →
      Eval ![z, x₁, x₂, x₃] f φ) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ → ∀ x₂, Eval (x₂ :> e) f ψ₂ → ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      Eval ![z, x₁, x₂, x₃] f φ by
    simpa [eval_nestFormulaeFunc, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
  grind

@[simp] lemma eval_nestFormulaeFunc₄ {φ : Semiformula L ξ 5}
    {ψ₁ ψ₂ ψ₃ ψ₄ : Semiformula L ξ (m + 1)} :
    Eval (z :> e) f (φ.nestFormulaeFunc ![ψ₁, ψ₂, ψ₃, ψ₄]) ↔
    ∀ x₁, Eval (x₁ :> e) f ψ₁ →
    ∀ x₂, Eval (x₂ :> e) f ψ₂ →
    ∀ x₃, Eval (x₃ :> e) f ψ₃ →
    ∀ x₄, Eval (x₄ :> e) f ψ₄ →
    Eval ![z, x₁, x₂, x₃, x₄] f φ := by
  suffices
    (∀ x₁ x₂ x₃ x₄,
      Eval (x₁ :> e) f ψ₁ →
      Eval (x₂ :> e) f ψ₂ →
      Eval (x₃ :> e) f ψ₃ →
      Eval (x₄ :> e) f ψ₄ →
      Eval ![z, x₁, x₂, x₃, x₄] f φ) ↔
    ( ∀ x₁, Eval (x₁ :> e) f ψ₁ →
      ∀ x₂, Eval (x₂ :> e) f ψ₂ →
      ∀ x₃, Eval (x₃ :> e) f ψ₃ →
      ∀ x₄, Eval (x₄ :> e) f ψ₄ →
      Eval ![z, x₁, x₂, x₃, x₄] f φ) by
    simpa [eval_nestFormulaeFunc, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
  grind

end Semiformula

namespace BinderNotation

@[simp] abbrev finSuccItr {n} (i : Fin n) : (m : ℕ) → Fin (n + m)
  | 0     => i
  | m + 1 => (finSuccItr i m).succ

open Semiterm Semiformula

/-! ### (Literal) Notation for terms -/

end BinderNotation

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.Vorspiel.Nat.Matrix (from Vendor/Foundation/Vorspiel/Nat/Matrix.lean) -/


section

namespace Nat

open Matrix

def natToVec : ℕ → (n : ℕ) → Option (Fin n → ℕ)
  | 0,     0     => some Matrix.vecEmpty
  | e + 1, n + 1 => Nat.natToVec e.unpair.2 n |>.map (e.unpair.1 :> ·)
  | _,     _     => none

variable {n : ℕ}

@[simp] lemma natToVec_vecToNat (v : Fin n → ℕ) : (vecToNat v).natToVec n = some v := by
  induction n
  · simp [*, Nat.natToVec, vecToNat, Matrix.empty_eq]
  case succ _ ih =>
    suffices v 0 :> v ∘ Fin.succ = v by
      simp only [vecToNat, foldr_succ, natToVec, unpair_pair, Option.map_eq_some_iff]
      use vecTail v
      simpa using! ih (vecTail v)
    exact funext (fun i ↦ i.cases (by simp) (by simp))

lemma lt_of_eq_natToVec {e : ℕ} {v : Fin n → ℕ}
    (h : e.natToVec n = some v) (i : Fin n) : v i < e := by
  induction n generalizing e with
  | zero => exact i.elim0
  | succ n ih =>
    cases e with
    | zero => simp [natToVec] at h
    | succ e =>
      simp only [natToVec, Option.map_eq_some_iff] at h
      rcases h with ⟨v, hnv, rfl⟩
      cases i using Fin.cases with
      | zero => simp [Nat.lt_succ_iff, unpair_left_le]
      | succ i =>
        simp only [cons_val_succ]
        exact lt_trans (ih hnv i) (Nat.lt_succ_iff.mpr <| unpair_right_le e)

/-- List form of `Nat.natToVec`: the same decoding, with the length out of the type. -/
def natToList : ℕ → List ℕ
  | 0 => []
  | e + 1 => e.unpair.1 :: natToList e.unpair.2
  decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le e)

lemma natToVec_eq_some_iff {e k : ℕ} {v : Fin k → ℕ} :
    e.natToVec k = some v ↔ natToList e = List.ofFn v := by
  induction k generalizing e with
  | zero =>
    cases e with
    | zero => simp [natToVec, natToList, Matrix.empty_eq]
    | succ e => simp [natToVec, natToList]
  | succ k ih =>
    cases e with
    | zero => simp [natToVec, natToList]
    | succ e =>
      rw [natToVec, natToList, List.ofFn_succ]
      constructor
      · rintro h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨w, hw, rfl⟩ := h
        rw [ih.mp hw]
        simp
      · rintro h
        rw [List.cons.injEq] at h
        obtain ⟨h0, hl⟩ := h
        refine Option.map_eq_some_iff.mpr ⟨fun i ↦ v i.succ, ih.mpr hl, ?_⟩
        exact funext fun i ↦ i.cases (by simp [h0]) (by simp)

/-- `natToVec` succeeds exactly when the length-free decoding has the expected length. -/
lemma natToVec_eq_none_of_length {e k : ℕ} (h : (natToList e).length ≠ k) :
    e.natToVec k = none := by
  rcases hv : e.natToVec k with _ | v
  · rfl
  · exact absurd (by rw [natToVec_eq_some_iff.mp hv]; simp) h

lemma natToVec_isSome_of_length {e k : ℕ} (h : (natToList e).length = k) :
    ∃ v : Fin k → ℕ, e.natToVec k = some v := by
  subst h
  refine ⟨fun i ↦ (natToList e).get i, natToVec_eq_some_iff.mpr ?_⟩
  exact (List.ofFn_get _).symm

end Nat

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Coding (from Vendor/Foundation/FirstOrder/Syntax/Classical/Coding.lean) -/


section

namespace FFL.FirstOrder

variable {L : Language} [(k : ℕ) → Encodable (L.Func k)]

variable {ξ : Type*} [Encodable ξ]
variable {n : ℕ}

open Encodable
namespace Semiterm

def toNat {n : ℕ} : Semiterm L ξ n → ℕ
  |                        #z => Nat.pair 0 z + 1
  |                        &x => Nat.pair 1 (encode x) + 1
  | func (arity := arity) f v =>
    (Nat.pair 2 <| Nat.pair arity <| Nat.pair (encode f) <| Matrix.vecToNat fun i ↦ toNat (v i)) + 1

def ofNat (n : ℕ) : ℕ → Option (Semiterm L ξ n)
  |     0 => none
  | e + 1 =>
    match e.unpair.1 with
    | 0 => if h : e.unpair.2 < n then some #⟨e.unpair.2, h⟩ else none
    | 1 => (decode e.unpair.2).map (&·)
    | 2 =>
      let arity := e.unpair.2.unpair.1
      let ef := e.unpair.2.unpair.2.unpair.1
      let ev := e.unpair.2.unpair.2.unpair.2
      match hv : ev.natToVec arity with
      | some v' =>
        (decode ef).bind fun f : L.Func arity ↦
        (Matrix.getM fun i ↦
          have : v' i < e + 1 :=
            Nat.lt_succ_iff.mpr
              <| le_trans (le_of_lt <| Nat.lt_of_eq_natToVec hv i)
              <| le_trans (Nat.unpair_right_le _)
              <| le_trans (Nat.unpair_right_le _)
              <| Nat.unpair_right_le _
          ofNat n (v' i)).map fun v : Fin arity → Semiterm L ξ n ↦
        func f v
      | none => none
    | _ => none

lemma ofNat_toNat {n : ℕ} : ∀ t : Semiterm L ξ n, ofNat n (toNat t) = some t
  |       #z => by simp [toNat, ofNat]
  |       &x => by simp [toNat, ofNat]
  | func f v => by
      suffices (Matrix.getM fun i ↦ ofNat n (v i).toNat) = some v by
        simp only [toNat, ofNat, Nat.unpair_pair]
        rw [Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair, Nat.natToVec_vecToNat]
        simpa
      have : (fun i ↦ ofNat n (toNat (v i))) = (fun i ↦ pure (v i)) :=
        funext <| fun i ↦ ofNat_toNat (v i)
      simp [this]

instance encodable : Encodable (Semiterm L ξ n) where
  encode := toNat
  decode := ofNat n
  encodek := ofNat_toNat

lemma encode_eq_toNat (t : Semiterm L ξ n) : encode t = toNat t := rfl

lemma toNat_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    toNat (func f v) =
      (Nat.pair 2 <| Nat.pair k <| Nat.pair (encode f) <|
        Matrix.vecToNat fun i ↦ toNat (v i)) + 1 := rfl

@[simp] lemma encode_emb (t : ClosedSemiterm L n) :
    encode (Rew.emb t : Semiterm L ξ n) = encode t := by
  simp only [encode_eq_toNat]
  induction t
  · simp [toNat]
  · contradiction
  · simp [Rew.func, toNat_func, *]

end Semiterm

namespace Semiformula

variable [(k : ℕ) → Encodable (L.Rel k)]

def toNat {n : ℕ} : Semiformula L ξ n → ℕ
  | rel (arity := arity) R v =>
    (Nat.pair 0 <| arity.pair <| (encode R).pair <| Matrix.vecToNat fun i ↦ encode (v i)) + 1
  | nrel (arity := arity) R v =>
    (Nat.pair 1 <| arity.pair <| (encode R).pair <| Matrix.vecToNat fun i ↦ encode (v i)) + 1
  |                         ⊤ => (Nat.pair 2 0) + 1
  |                         ⊥ => (Nat.pair 3 0) + 1
  |                     φ ⋏ ψ => (Nat.pair 4 <| φ.toNat.pair ψ.toNat) + 1
  |                     φ ⋎ ψ => (Nat.pair 5 <| φ.toNat.pair ψ.toNat) + 1
  |                      ∀¹ φ => (Nat.pair 6 <| φ.toNat) + 1
  |                      ∃¹ φ => (Nat.pair 7 <| φ.toNat) + 1

def ofNat : (n : ℕ) → ℕ → Option (Semiformula L ξ n)
  | _,     0 => none
  | n, e + 1 =>
    let idx := e.unpair.1
    let c := e.unpair.2
    match idx with
    | 0 =>
      let arity := c.unpair.1
      let eR := c.unpair.2.unpair.1
      let ev := c.unpair.2.unpair.2
      match ev.natToVec arity with
      | some v' =>
          (decode eR).bind fun R : L.Rel arity ↦
          (Matrix.getM fun i ↦ decode (v' i)).map fun v : Fin arity → Semiterm L ξ n ↦
          rel R v
      | none => none
    | 1 =>
      let arity := c.unpair.1
      let eR := c.unpair.2.unpair.1
      let ev := c.unpair.2.unpair.2
      match ev.natToVec arity with
      | some v' =>
          (decode eR).bind fun R : L.Rel arity ↦
          (Matrix.getM fun i ↦ decode (v' i)).map fun v : Fin arity → Semiterm L ξ n ↦
          nrel R v
      | none => none
    | 2 => some ⊤
    | 3 => some ⊥
    | 4 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ ← ofNat n c.unpair.1
        let ψ ← ofNat n c.unpair.2
        return φ ⋏ ψ
    | 5 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ ← ofNat n c.unpair.1
        let ψ ← ofNat n c.unpair.2
        return φ ⋎ ψ
    | 6 =>
      have : c < e + 1 := Nat.lt_succ_iff.mpr <| Nat.unpair_right_le _
      do
        let φ ← ofNat (n + 1) c
        return ∀¹ φ
    | 7 =>
      have : c < e + 1 := Nat.lt_succ_iff.mpr <| Nat.unpair_right_le _
      do
        let φ ← ofNat (n + 1) c
        return ∃¹ φ
    | _ => none

lemma ofNat_toNat {n : ℕ} : ∀ φ : Semiformula L ξ n, ofNat n (toNat φ) = some φ
  |  rel R v => by
    simp only [toNat, ofNat, Nat.unpair_pair]
    rw [Nat.unpair_pair, Nat.unpair_pair]
    simp
  | nrel R v => by
    simp only [toNat, ofNat, Nat.unpair_pair]
    rw [Nat.unpair_pair, Nat.unpair_pair]
    simp
  |        ⊤ => by simp [toNat, ofNat]
  |        ⊥ => by simp [toNat, ofNat]
  |    φ ⋎ ψ => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  |    φ ⋏ ψ => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  |     ∀¹ φ => by simp [toNat, ofNat, ofNat_toNat φ]
  |     ∃¹ φ => by simp [toNat, ofNat, ofNat_toNat φ]

instance encodable : Encodable (Semiformula L ξ n) where
  encode := toNat
  decode := ofNat n
  encodek := ofNat_toNat

open Encodable

lemma encode_eq_toNat
    (φ : Semiformula L ξ n) : encode φ = toNat φ := rfl

lemma encode_rel {arity : ℕ} (R : L.Rel arity) (v : Fin arity → Semiterm L ξ n) :
    encode (Semiformula.rel R v) =
      (Nat.pair 0 <| arity.pair <| (encode R).pair <|
        Matrix.vecToNat fun i ↦ encode (v i)) + 1 := rfl

lemma encode_nrel {arity : ℕ} (R : L.Rel arity) (v : Fin arity → Semiterm L ξ n) :
    encode (Semiformula.nrel R v) =
      (Nat.pair 1 <| arity.pair <| (encode R).pair <|
        Matrix.vecToNat fun i ↦ encode (v i)) + 1 := rfl

lemma encode_verum : encode (⊤ : Semiformula L ξ n) = (Nat.pair 2 0) + 1 := rfl

lemma encode_falsum : encode (⊥ : Semiformula L ξ n) = (Nat.pair 3 0) + 1 := rfl

lemma encode_and (φ ψ : Semiformula L ξ n) :
    encode (φ ⋏ ψ) = (Nat.pair 4 <| φ.toNat.pair ψ.toNat) + 1 := rfl

lemma encode_or (φ ψ : Semiformula L ξ n) :
    encode (φ ⋎ ψ) = (Nat.pair 5 <| φ.toNat.pair ψ.toNat) + 1 := rfl

lemma encode_all (φ : Semiformula L ξ (n + 1)) : encode (∀¹ φ) = (Nat.pair 6 <| φ.toNat) + 1 := rfl

lemma encode_ex (φ : Semiformula L ξ (n + 1)) : encode (∃¹ φ) = (Nat.pair 7 <| φ.toNat) + 1 := rfl

@[simp] lemma encode_emb (σ : Semisentence L n) :
    encode (Rewriting.emb σ : Semiformula L ξ n) = encode σ := by
  induction σ using rec' <;>
    simp [encode_rel, encode_nrel, encode_verum, encode_falsum, encode_and, encode_or, encode_all,
      encode_ex, ← encode_eq_toNat, *]

@[simp] lemma encode_inj_sentence {σ : Semisentence L n} {φ : Semiformula L ξ n} :
    encode φ = encode σ ↔ φ = Rewriting.emb σ := by
  constructor
  · intro h; apply encode_inj.mp; simpa
  · rintro rfl; simp

@[simp] lemma encode_inj_sentence' {σ : Semisentence L n} {φ : Semiformula L ξ n} :
    encode σ = encode φ ↔ φ = Rewriting.emb σ := by rw [←encode_inj_sentence, eq_comm]

end Semiformula

section

variable {L : Language} [L.Encodable]

instance Semiterm.countable [Countable ξ] : Countable (Semiterm L ξ n) := by
  have : Encodable ξ := Encodable.ofCountable ξ
  exact Encodable.countable

instance Semiformula.countable [Countable ξ] : Countable (Semiformula L ξ n) := by
  have : Encodable ξ := Encodable.ofCountable ξ
  exact Encodable.countable

end

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Ultraproduct (from Vendor/Foundation/FirstOrder/Tarski/Ultraproduct.lean) -/


section
namespace FFL

namespace FirstOrder

section

universe u v

variable {L : Language.{u}} {ξ : Type v}
  {I : Type u} (A : I → Type u)
  [s : (i : I) → FirstOrder.Tarski.Structure L (A i)]
  (𝓤 : Ultrafilter I)

namespace Tarski.Structure

structure Uprod (𝓤 : Ultrafilter I) where
  val : (i : I) → A i

instance UprodStruc : Tarski.Structure L (Uprod A 𝓤) where
  func := fun _ f v => ⟨fun i ↦ (s i).func f (fun x ↦ (v x).val i)⟩
  rel  := fun _ r v => {i | (s i).rel r (fun x ↦ (v x).val i)} ∈ 𝓤

instance [Nonempty I] [(i : I) → Nonempty (A i)] : Nonempty (Uprod A 𝓤) :=
  Nonempty.map (⟨·⟩) inferInstance

@[simp] lemma func_Uprod {k} (f : L.Func k) (v : Fin k → Uprod A 𝓤) :
    Tarski.Structure.func f v = ⟨fun i ↦ (s i).func f (fun x ↦ (v x).val i)⟩ := rfl

@[simp] lemma rel_Uprod {k} (r : L.Rel k) (v : Fin k → Uprod A 𝓤) :
    Tarski.Structure.rel r v ↔ {i | (s i).rel r (fun x ↦ (v x).val i)} ∈ 𝓤 := of_eq rfl

end Tarski.Structure

namespace Semiterm

open Tarski.Structure

variable {n : ℕ} (e : Fin n → Uprod A 𝓤) (ε : ξ → Uprod A 𝓤)

lemma val_Uprod (t : Semiterm L ξ n) :
    t.val e ε = ⟨fun i ↦ t.val (fun x ↦ (e x).val i) (fun x ↦ (ε x).val i)⟩ := by
  induction t <;> simp [*, val_func, Function.comp_def]

end Semiterm

open Tarski.Structure

variable {A} {𝓤}

namespace Semiformula

variable {n : ℕ} {e : Fin n → Uprod A 𝓤} {ε : ξ → Uprod A 𝓤}

lemma val_vecCons_val_eq {z : Uprod A 𝓤} {i : I} :
    (z.val i :> fun x ↦ (e x).val i) = (fun x ↦ ((z :> e) x).val i) := by
  simp [Matrix.comp_vecCons (Uprod.val · i), Function.comp_def]

lemma eval_Uprod [(i : I) → Nonempty (A i)] {φ : Semiformula L ξ n} :
    φ.Eval e ε ↔ {i | Eval (fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ} ∈ 𝓤 := by
  induction φ using rec'
  case hverum =>
    suffices Set.univ ∈ 𝓤 by simp [*]
    exact Filter.univ_mem
  case hfalsum =>
    simp
  case hrel k r v =>
    simp [Semiterm.val_Uprod, Function.comp_def]
  case hnrel k r v =>
    simpa [*, eval_nrel, Semiterm.val_Uprod, Function.comp_def]
      using! Ultrafilter.compl_mem_iff_notMem.symm
  case hand =>
    simpa [*, -Filter.inter_mem_iff, Function.comp_def] using! Filter.inter_mem_iff.symm
  case hor φ ψ ihp ihq =>
    simpa [*, -Ultrafilter.union_mem_iff, Function.comp_def] using! Ultrafilter.union_mem_iff.symm
  case hall φ _ =>
    suffices
      (∀ x : Uprod A 𝓤, {i | (Eval (fun j ↦ ((x :> e) j).val i) fun x ↦ (ε x).val i) φ} ∈ 𝓤) ↔
      {i | ∀ a : A i, (Eval (a :> fun x ↦ (e x).val i) fun z ↦ (ε z).val i) φ} ∈ 𝓤 by simp [*]
    constructor
    · intro h
      let z : Uprod A 𝓤 := ⟨fun i =>
        Classical.epsilon (fun z => ¬Eval (z :> fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ)⟩
      exact Filter.mem_of_superset (h z) (by
        intro i hι a
        have : Eval (z.val i :> fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ :=
          by rw [val_vecCons_val_eq]; exact hι
        by_contra hc
        have : ¬Eval (M := A i) (z.val i :> fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ :=
          Classical.epsilon_spec (p := fun z ↦ ¬(Eval (z :> fun x ↦ (e x).val i) _ φ)) ⟨a, hc⟩
        contradiction)
    · intro h x
      exact Filter.mem_of_superset h (by intro i h; simpa [val_vecCons_val_eq] using h (x.val i))
  case hexs φ _ =>
    suffices
      (∃ x, {i | (Eval (fun x_1 ↦ ((x :> e) x_1).val i) fun x ↦ (ε x).val i) φ} ∈ 𝓤) ↔
      {i | ∃ x, (Eval (x :> fun x ↦ (e x).val i) fun x ↦ (ε x).val i) φ} ∈ 𝓤 by simp [*]
    constructor
    · rintro ⟨x, hx⟩
      exact Filter.mem_of_superset hx <| by
        intro i h
        use x.val i
        simpa [val_vecCons_val_eq] using h
    · intro h
      let z : Uprod A 𝓤 := ⟨fun i =>
        Classical.epsilon (fun z => Eval (z :> fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ)⟩
      use z
      exact Filter.mem_of_superset h (by
        intro i; rintro ⟨x, hx⟩
        have : Eval (z.val i :> fun x ↦ (e x).val i) (fun x ↦ (ε x).val i) φ :=
          Classical.epsilon_spec (p := fun z ↦ Eval (z :> fun x ↦ (e x).val i) _ φ) ⟨x, hx⟩
        rw [val_vecCons_val_eq] at this; exact this)

lemma val_Uprod [(i : I) → Nonempty (A i)] {φ : Formula L ξ} :
    Evalf ε φ ↔ {i | Evalf (fun x ↦ (ε x).val i) φ} ∈ 𝓤 := by
  simp [Evalf, eval_Uprod, Matrix.empty_eq]

end Semiformula

lemma models_Uprod [Nonempty I] [(i : I) → Nonempty (A i)] {φ : Sentence L} :
    (Uprod A 𝓤)↓[L] ⊧ φ ↔ {i | (A i)↓[L] ⊧ φ} ∈ 𝓤 := by
  simp [models_iff, Semiformula.val_Uprod, Empty.eq_elim]

variable (A)

def Sentence.domain [(i : I) → Nonempty (A i)] (φ : Sentence L) := {i | (A i)↓[L] ⊧ φ}

end

section

universe u

variable {L : Language.{u}} {T : Theory L}

abbrev FinSubtheory (T : Theory L) := {t : Finset (Sentence L) // ↑t ⊆ T}

variable (A : FinSubtheory T → Type u) [s : (i : FinSubtheory T) → Tarski.Structure L (A i)]

instance : Nonempty (FinSubtheory T) := ⟨∅, by simp⟩

lemma ultrafilter_exists [(t : FinSubtheory T) → Nonempty (A t)]
    (H : ∀ (i : FinSubtheory T), (A i)↓[L] ⊧* (i.val : Theory L)) :
    ∃ 𝓤 : Ultrafilter (FinSubtheory T), Set.image (Sentence.domain A) T ⊆ 𝓤.sets :=
  Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ (by
    have : DecidableEq (Set (FinSubtheory T)) := fun _ _ => Classical.propDecidable _
    intro t ht
    have : ∃ t' : Finset (Sentence L), ↑t' ⊆ T ∧ Finset.image (Sentence.domain A) t' = t := by
      simpa [Finset.subset_set_image_iff] using ht
    rcases this with ⟨t, htT, rfl⟩
    exact ⟨⟨t, htT⟩, by
      suffices ∀ i ∈ t, (A ⟨t, htT⟩)↓[L] ⊧ i by simpa [Sentence.domain] using this
      intro i hi; exact (H ⟨t, htT⟩).models_set hi⟩)

lemma compactness_aux :
    Satisfiable T ↔ ∀ i : FinSubtheory T, Satisfiable (i.val : Theory L) := by
  constructor
  · rintro h ⟨t, ht⟩; exact Semantics.Satisfiable.of_subset h ht
  · intro h
    have : ∀ i : FinSubtheory T, ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M),
        M ↓[L] ⊧* (i.val : Theory L) :=
      by intro i; exact satisfiable_iff.mp (h i)
    choose A si s hA using this
    have : ∃ 𝓤 : Ultrafilter (FinSubtheory T),
        Set.image (Sentence.domain A) T ⊆ 𝓤.sets := ultrafilter_exists A hA
    rcases this with ⟨𝓤, h𝓤⟩
    have : (Tarski.Structure.Uprod A 𝓤)↓[L] ⊧* T :=
      ⟨by intro σ hσ; exact models_Uprod.mpr (h𝓤 <| Set.mem_image_of_mem (Sentence.domain A) hσ)⟩
    exact satisfiable_intro (Tarski.Structure.Uprod A 𝓤) this

theorem compact :
    Satisfiable T ↔ ∀ u : Finset (Sentence L), ↑u ⊆ T → Satisfiable (u : Theory L) := by
  rw [compactness_aux]; simp

instance : Compact (Tarski.SmallStruc L) := ⟨compact⟩

end

end FirstOrder

end FFL
end

section
/-! unit: Foundation.Vorspiel.Finset.Card (from Vendor/Foundation/Vorspiel/Finset/Card.lean) -/


section

namespace Finset

variable {α} {s t : Finset α}

lemma ssubset_of_subset_lt_card
  (h_subset : s ⊆ t)
  (h_card_le : s.card < t.card) : s ⊂ t := by
  constructor;
  · assumption;
  · by_contra hC;
    have : t = s := Finset.eq_iff_card_le_of_subset hC |>.mp (by omega);
    subst this;
    simp at h_card_le;

lemma eq_card_of_eq (h : s = t) : s.card = t.card := by tauto;

lemma sum_le_card
  {n} {f : α → ℕ}
  (hf : ∀ a ∈ s, f a ≤ n)
  : (∑ a ∈ s, f a) ≤ s.card * n :=
  calc
    _ ≤ (∑ x ∈ s, n) := by apply Finset.sum_le_sum hf
    _ = s.card * n   := by simp_all;

end Finset

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Eq (from Vendor/Foundation/FirstOrder/Syntax/Classical/Eq.lean) -/


section

namespace Matrix

variable {α : Type*}

def iget {k : ℕ} [Inhabited α] (v : Fin k → α) (x : ℕ) : α :=
  if h : x < k then v ⟨x, h⟩ else default

end Matrix

namespace FFL

namespace FirstOrder

variable {L : Language} {ξ : Type*} [Semiformula.Operator.Eq L]

namespace Theory

section Eq

variable (L)

abbrev Eq.refl : Sentence L := (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 0)]))

abbrev Eq.symm : Sentence L := (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)]))))

abbrev Eq.trans : Sentence L := (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 0)]))))))

variable {L}

abbrev Eq.funcExt {k} (f : L.Func k) : Sentence L :=
  let σ : Semisentence L (k + k) :=
    (Matrix.conj fun i : Fin k ↦ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar (i.addCast k)), (Semiterm.bvar (i.addNat k))])) 🡒
      op(=).operator
        ![Semiterm.func f (fun i ↦ #(i.addCast k)), Semiterm.func f (fun i ↦ #(i.addNat k))]
  ∀¹* σ

abbrev Eq.relExt {k} (r : L.Rel k) : Sentence L :=
  let σ : Semisentence L (k + k) :=
    (Matrix.conj fun i : Fin k ↦ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar (i.addCast k)), (Semiterm.bvar (i.addNat k))])) 🡒
      Semiformula.rel r (fun i ↦ #(i.addCast k)) 🡒 Semiformula.rel r (fun i ↦ #(i.addNat k))
  ∀¹* σ

variable (L)

inductive eqAxiom : Theory L
  | refl : eqAxiom (Eq.refl L)
  | symm : eqAxiom (Eq.symm L)
  | trans : eqAxiom (Eq.trans L)
  | funcExt {k} (f : L.Func k) : eqAxiom (Eq.funcExt f)
  | relExt {k} (r : L.Rel k) : eqAxiom (Eq.relExt r)

notation "𝗘𝗤" => eqAxiom

variable {L}

lemma Eq.defeq :
    𝗘𝗤 L = {Eq.refl L, Eq.symm L, Eq.trans L}
      ∪ Set.range (fun f : (k : ℕ) × L.Func k ↦ Eq.funcExt f.2)
      ∪ Set.range (fun f : (k : ℕ) × L.Rel k ↦ Eq.relExt f.2) := by
  ext φ; constructor
  · rintro ⟨⟩
    case refl => simp
    case symm => simp
    case trans => simp
    case funcExt k f =>
      left; right; exact ⟨⟨k, f⟩, rfl⟩
    case relExt k r =>
      right; exact ⟨⟨k, r⟩, rfl⟩
  · rintro (((rfl | rfl | rfl) | ⟨f, rfl⟩) | ⟨r, rfl⟩)
    · exact eqAxiom.refl
    · exact eqAxiom.symm
    · exact eqAxiom.trans
    · exact eqAxiom.funcExt _
    · exact eqAxiom.relExt _

@[simp] lemma EqAxiom.finite [L.Finite] : Set.Finite (𝗘𝗤 L) := by
  have : Fintype ((k : ℕ) × L.Func k) := Language.Finite.func
  have : Fintype ((k : ℕ) × L.Rel k) := Language.Finite.rel
  rw [Eq.defeq]
  simp [Set.finite_range]

end Eq

end Theory

namespace Semiformula

def existsUnique {ξ} {n : ℕ} (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 1)))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2)))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))))

prefix:64 "∃¹! " => existsUnique

end Semiformula

namespace BinderNotation


end BinderNotation

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Elementary (from Vendor/Foundation/FirstOrder/Tarski/Elementary.lean) -/


section
set_option autoImplicit true

namespace FFL.FirstOrder

universe u

section

variable {L : Language}
variable {M : Type*} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*}
variable [Nonempty M] [Nonempty M₁] [Nonempty M₂] [Nonempty M₃]
  [s : Tarski.Structure L M] [s₁ : Tarski.Structure L M₁] [s₂ : Tarski.Structure L M₂]
  [s₃ : Tarski.Structure L M₃]

namespace Tarski.Structure

variable (L M M₁ M₂ M₃)

structure Hom where
  toFun : M₁ → M₂
  func' : ∀ {k} (f : L.Func k) (v : Fin k → M₁), toFun (s₁.func f v) = s₂.func f (toFun ∘ v)
  rel' : ∀ {k} (r : L.Rel k) (v : Fin k → M₁), s₁.rel r v → s₂.rel r (toFun ∘ v)

notation:25 M " →ₛ[" L "] " M' => Hom L M M'

structure Embedding extends M₁ →ₛ[L] M₂ where
  toFun_inj : Function.Injective toFun
  rel_inv' {k} (r : L.Rel k) (v : Fin k → M₁) : s₂.rel r (toFun ∘ v) → s₁.rel r v

notation:25 M " ↪ₛ[" L "] " M' => Embedding L M M'

structure Iso extends M₁ ↪ₛ[L] M₂ where
  toFun_bij : Function.Bijective toFun

notation:25 M " ≃ₛ[" L "] " M' => Iso L M M'

@[ext] structure ClosedSubset where
  domain : Set M
  domain_closed : ∀ {k} (f : L.Func k) {v : Fin k → M}, (∀ i, v i ∈ domain) → s.func f v ∈ domain

class HomClass (F : Type*) (L : outParam (Language.{u}))
    (M₁ : outParam (Type*)) (M₂ : outParam (Type*)) [s₁ : Tarski.Structure L M₁]
    [s₂ : Tarski.Structure L M₂] [FunLike F M₁ M₂] where
  map_func : ∀ (h : F) {k} (f : L.Func k) (v : Fin k → M₁), h (func f v) = func f (h ∘ v)
  map_rel : ∀ (h : F) {k} (r : L.Rel k) (v : Fin k → M₁), s₁.rel r v → s₂.rel r (h ∘ v)

class EmbeddingClass (F : Type*) (L : outParam (Language.{u}))
    (M₁ : outParam (Type*)) (M₂ : outParam (Type*)) [s₁ : Tarski.Structure L M₁]
    [s₂ : Tarski.Structure L M₂] [FunLike F M₁ M₂]
    extends HomClass F L M₁ M₂ where
  map_inj (f : F) : Function.Injective f
  map_rel_inv (f : F) {k} (r : L.Rel k) (v : Fin k → M₁) : s₂.rel r (f ∘ v) → s₁.rel r v

class IsoClass (F : Type*) (L : outParam (Language.{u}))
    (M₁ : outParam (Type*)) (M₂ : outParam (Type*)) [s₁ : Tarski.Structure L M₁]
    [s₂ : Tarski.Structure L M₂] [FunLike F M₁ M₂]
    extends EmbeddingClass F L M₁ M₂ where
  map_bij (f : F) : Function.Bijective f

variable {L M M₁ M₂ M₃}

instance : FunLike (M₁ →ₛ[L] M₂) M₁ M₂ where
  coe := fun φ => φ.toFun
  coe_injective := fun φ ψ h => by
    rcases φ; rcases ψ
    simp only [Hom.mk.injEq] at h ⊢
    ext; exact congr_fun h _

instance : HomClass (M₁ →ₛ[L] M₂) L M₁ M₂ where
  map_func := Hom.func'
  map_rel := Hom.rel'

omit [Nonempty M₁] [Nonempty M₂]
@[ext] lemma Hom.ext (φ ψ : M₁ →ₛ[L] M₂) (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

namespace HomClass

variable {F : Type*} [FunLike F M₁ M₂] [HomClass F L M₁ M₂] (φ : F)

@[ext] lemma ext (φ ψ : F) (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

protected lemma func {k} (f : L.Func k) (v : Fin k → M₁) :
    φ (s₁.func f v) = s₂.func f (φ ∘ v) := map_func φ f v

protected lemma rel {k} (r : L.Rel k) (v : Fin k → M₁) :
    s₁.rel r v → s₂.rel r (φ ∘ v) := map_rel φ r v

lemma val_term (e : Fin n → M₁) (ε : ξ → M₁) (t : Semiterm L ξ n) :
    φ (t.val e ε) = t.val (φ ∘ e) (φ ∘ ε) := by
  induction t <;> simp [*, HomClass.func, Function.comp_def]

end HomClass

instance : FunLike (M₁ ↪ₛ[L] M₂) M₁ M₂ where
  coe := fun φ => φ.toFun
  coe_injective := fun φ ψ h => by
    rcases φ; rcases ψ; simp only [Embedding.mk.injEq] at h ⊢; ext; exact congr_fun h _

instance : EmbeddingClass (M₁ ↪ₛ[L] M₂) L M₁ M₂ where
  map_func := fun φ => φ.func'
  map_rel := fun φ => φ.rel'
  map_inj := Embedding.toFun_inj
  map_rel_inv := fun φ => φ.rel_inv'

@[ext] lemma Embedding.ext (φ ψ : M₁ ↪ₛ[L] M₂) (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

namespace EmbeddingClass
open HomClass
variable {F : Type*} [FunLike F M₁ M₂] [EmbeddingClass F L M₁ M₂] (φ : F)

def toEmbedding : M₁ ↪ M₂ where
  toFun := φ
  inj'  := map_inj φ

protected lemma func {k} (f : L.Func k) (v : Fin k → M₁) :
    φ (s₁.func f v) = s₂.func f (φ ∘ v) := map_func φ f v

protected lemma rel {k} (r : L.Rel k) (v : Fin k → M₁) :
    s₂.rel r (φ ∘ v) ↔ s₁.rel r v := ⟨map_rel_inv φ r v, HomClass.rel φ r v⟩

end EmbeddingClass

instance : FunLike (M₁ ≃ₛ[L] M₂) M₁ M₂ where
  coe := fun φ => φ.toFun
  coe_injective := fun φ ψ h => by
    rcases φ; rcases ψ; simp only [Iso.mk.injEq] at h ⊢; ext; exact congr_fun h _

instance : IsoClass (M₁ ≃ₛ[L] M₂) L M₁ M₂ where
  map_func := fun φ => φ.func'
  map_rel := fun φ => φ.rel'
  map_inj := fun φ => φ.toFun_inj
  map_rel_inv := fun φ => φ.rel_inv'
  map_bij := fun φ => φ.toFun_bij

@[ext] lemma Iso.ext (φ ψ : M₁ ≃ₛ[L] M₂) (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

namespace IsoClass

end IsoClass

namespace ClosedSubset

variable (u : ClosedSubset L M)

instance : SetLike (ClosedSubset L M) M := ⟨ClosedSubset.domain, fun _ _ ↦ ClosedSubset.ext⟩

omit [Nonempty M]
lemma closed {k} (f : L.Func k) {v : Fin k → M} (hv : ∀ i, v i ∈ u) : s.func f v ∈ u :=
  u.domain_closed f hv

instance toStructure (u : ClosedSubset L M) : Tarski.Structure L u where
  func := fun k f v => ⟨s.func f (fun i ↦ ↑(v i)), u.closed f (by simp)⟩
  rel := fun k r v => s.rel r (fun i ↦ v i)

protected lemma func {k} (f : L.Func k) (v : Fin k → u) :
    u.toStructure.func f v = s.func f (fun i ↦ v i) := rfl

protected lemma rel {k} (r : L.Rel k) (v : Fin k → u) :
    u.toStructure.rel r v ↔ s.rel r (fun i ↦ v i) := of_eq rfl

def inclusion : u ↪ₛ[L] M where
  toFun := Subtype.val
  func' := by simp [ClosedSubset.func, Function.comp_def]
  rel' := by simp [ClosedSubset.rel, Function.comp_def]
  rel_inv' := by simp [ClosedSubset.rel, Function.comp_def]
  toFun_inj := Subtype.val_injective

end ClosedSubset

end Tarski.Structure

namespace Semiformula
open Tarski.Structure

variable {F : Type*} [FunLike F M₁ M₂] [EmbeddingClass F L M₁ M₂] (Θ : F)
variable {e₁ : Fin n → M₁} {ε₁ : ξ → M₁}


omit [Nonempty M₁] [Nonempty M₂]
lemma eval_hom_iff_of_open {n} {e₁ : Fin n → M₁} {ε₁ : ξ → M₁} {φ : Semiformula L ξ n}
    (h : φ.Open) :
    φ.Eval e₁ ε₁ ↔ φ.Eval (Θ ∘ e₁) (Θ ∘ ε₁) :=
  match φ with
  | rel r v | nrel r v => by simp [Function.comp_def, ←EmbeddingClass.rel Θ, HomClass.val_term]
  | ⊤ | ⊥ => by simp
  | φ ⋏ ψ | φ ⋎ ψ => by simp at h ⊢; simp [eval_hom_iff_of_open h.1, eval_hom_iff_of_open h.2]

lemma eval_hom_allClosure {n} {ε₁ : ξ → M₁} {φ : Semiformula L ξ n} (hp : φ.Open) :
    (∀¹* φ).Evalf (Θ ∘ ε₁) → (∀¹* φ).Evalf ε₁ := by
  simp only [eval_allClosure]
  intro h e₁; exact (eval_hom_iff_of_open Θ hp).mpr (h (Θ ∘ e₁))

end Semiformula

end

section

variable {L : Language} {M : Type*} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*}
variable [Nonempty M] [Nonempty M₁] [Nonempty M₂] [Nonempty M₃]
  [s : Tarski.Structure L M] [s₁ : Tarski.Structure L M₁] [s₂ : Tarski.Structure L M₂]
  [s₃ : Tarski.Structure L M₃]

namespace Tarski.Structure

variable (L M₁ M₂)

class ElementaryEquiv : Prop where
  models {φ : Sentence L} : M₁↓[L] ⊧ φ ↔ M₂↓[L] ⊧ φ

notation:50 M₁ " ≡ₑ[" L "] " M₂ => ElementaryEquiv L M₁ M₂

variable {L M₁ M₂}

namespace ElementaryEquiv

@[refl] instance refl (M) [Nonempty M] [Tarski.Structure L M] : M ≡ₑ[L] M := ⟨by rfl⟩

@[symm] lemma symm : (M₁ ≡ₑ[L] M₂) → (M₂ ≡ₑ[L] M₁) := fun h ↦ ⟨h.models.symm⟩

@[trans] lemma trans : (M₁ ≡ₑ[L] M₂) → (M₂ ≡ₑ[L] M₃) → (M₁ ≡ₑ[L] M₃) :=
  fun h₁ h₂ ↦ ⟨Iff.trans h₁.models h₂.models⟩

lemma modelsTheory [h : M₁ ≡ₑ[L] M₂] {T : Theory L} :
    M₁↓[L] ⊧* T ↔ M₂↓[L] ⊧* T := by simp [models_theory_iff, h.models]

variable (M₁ M₂)

lemma modelsTheory' [M₁ ≡ₑ[L] M₂] (T : Theory L) [h : M₂↓[L] ⊧* T] :
    M₁↓[L] ⊧* T := modelsTheory.mpr h

variable {M₁ M₂}

lemma ofEquiv [Nonempty N] (Θ : M ≃ N) :
    letI : Tarski.Structure L N := Tarski.Structure.ofEquiv Θ
    M ≡ₑ[L] N :=
  letI : Tarski.Structure L N := Tarski.Structure.ofEquiv Θ
  ⟨by simp [models_iff, Empty.eq_elim, Tarski.Structure.evalf_ofEquiv_iff (Θ := Θ)]⟩

omit [Nonempty M₁] [Nonempty M₂] in
lemma val_eq_of_equiv {f₁ f₂ b₁ b₂}
    (I : M₁ ≃ M₂)
    (hf : ∀ x, I (f₁ x) = f₂ x) (hb : ∀ x, I (b₁ x) = b₂ x)
    (hfunc : ∀ {k} (f : L.Func k) {v₁ : Fin k → M₁} {v₂ : Fin k → M₂},
      (∀ i, I (v₁ i) = v₂ i) → I (s₁.func f v₁) = s₂.func f v₂)
    (t : Semiterm L ξ n) :
    I (t.val b₁ f₁) = t.val b₂ f₂ :=
  match t with
  | #x => by simp [hb]
  | &x => by simp [hf]
  | .func f v => by
    have ih : ∀ i, I ((v i).val b₁ f₁) = (v i).val b₂ f₂ := fun i ↦
      val_eq_of_equiv I hf hb hfunc (v i)
    simp [hfunc, ih, Function.comp_def]

omit [Nonempty M₁] [Nonempty M₂] in
lemma eval_iff_of_equiv {f₁ f₂ b₁ b₂}
    (I : M₁ ≃ M₂)
    (hf : ∀ x, I (f₁ x) = f₂ x) (hb : ∀ x, I (b₁ x) = b₂ x)
    (hrel : ∀ {k} (R : L.Rel k) {v₁ : Fin k → M₁} {v₂ : Fin k → M₂},
      (∀ i, I (v₁ i) = v₂ i) → (s₁.rel R v₁ ↔ s₂.rel R v₂))
    (hfunc : ∀ {k} (f : L.Func k) {v₁ : Fin k → M₁} {v₂ : Fin k → M₂},
      (∀ i, I (v₁ i) = v₂ i) → I (s₁.func f v₁) = s₂.func f v₂)
    (φ : Semiformula L ξ n) :
    φ.Eval b₁ f₁ ↔ φ.Eval b₂ f₂ :=
  match φ with
  | .rel R v => by
    simpa [Function.comp_def] using hrel R fun i ↦ val_eq_of_equiv I hf hb hfunc (v i)
  | .nrel R v => by
    simpa [Function.comp_def] using not_congr <| hrel R fun i ↦ val_eq_of_equiv I hf hb hfunc (v i)
  | ⊤ => by simp
  | ⊥ => by simp
  | φ ⋏ ψ => by
    simp [eval_iff_of_equiv I hf hb hrel hfunc φ, eval_iff_of_equiv I hf hb hrel hfunc ψ]
  | φ ⋎ ψ => by
    simp [eval_iff_of_equiv I hf hb hrel hfunc φ, eval_iff_of_equiv I hf hb hrel hfunc ψ]
  | ∀¹ φ => by
    suffices
      (∀ x₁ : M₁, φ.Eval (x₁ :> b₁) f₁) ↔ (∀ x₂ : M₂, φ.Eval (x₂ :> b₂) f₂) by simpa
    constructor
    · intro h x₂
      have : φ.Eval (I.symm x₂ :> b₁) f₁ ↔ φ.Eval (x₂ :> b₂) f₂ :=
        eval_iff_of_equiv I (b₁ := I.symm x₂ :> b₁) (b₂ := x₂ :> b₂) hf
          (by intro i; cases i using Fin.cases <;> simp [hb])
          hrel hfunc φ
      exact this.mp (h (I.symm x₂))
    · intro h x₁
      have : φ.Eval (x₁ :> b₁) f₁ ↔ φ.Eval (I x₁ :> b₂) f₂ :=
        eval_iff_of_equiv I (b₁ := x₁ :> b₁) (b₂ := I x₁ :> b₂) hf
          (by intro i; cases i using Fin.cases <;> simp [hb])
          hrel hfunc φ
      exact this.mpr (h _)
  | ∃¹ φ => by
    suffices
      (∃ x₁, φ.Eval (x₁ :> b₁) f₁) ↔ (∃ x₂, φ.Eval (x₂ :> b₂) f₂) by simpa
    constructor
    · rintro ⟨x₁, h⟩
      have : φ.Eval (x₁ :> b₁) f₁ ↔ φ.Eval (I x₁ :> b₂) f₂ :=
        eval_iff_of_equiv I (b₁ := x₁ :> b₁) (b₂ := I x₁ :> b₂) hf
          (by intro i; cases i using Fin.cases <;> simp [hb])
          hrel hfunc φ
      exact ⟨I x₁, this.mp h⟩
    · rintro ⟨x₂, h⟩
      have : φ.Eval (I.symm x₂ :> b₁) f₁ ↔ φ.Eval (x₂ :> b₂) f₂ :=
        eval_iff_of_equiv I (b₁ := I.symm x₂ :> b₁) (b₂ := x₂ :> b₂) hf
          (by intro i; cases i using Fin.cases <;> simp [hb])
          hrel hfunc φ
      exact ⟨I.symm x₂, this.mpr h⟩

lemma of_equiv
    (I : M₁ ≃ M₂)
    (hrel : ∀ {k} (R : L.Rel k) {v₁ : Fin k → M₁} {v₂ : Fin k → M₂},
      (∀ i, I (v₁ i) = v₂ i) → (s₁.rel R v₁ ↔ s₂.rel R v₂))
    (hfunc : ∀ {k} (f : L.Func k) {v₁ : Fin k → M₁} {v₂ : Fin k → M₂},
      (∀ i, I (v₁ i) = v₂ i) → I (s₁.func f v₁) = s₂.func f v₂) :
    M₁ ≡ₑ[L] M₂ := ⟨fun {φ} ↦
  eval_iff_of_equiv
    (b₁ := ![]) (b₂ := ![]) (f₁ := Empty.elim) (f₂ := Empty.elim) I (by simp) (by simp)
    hrel hfunc φ⟩

end ElementaryEquiv

end Tarski.Structure

end

end  FFL.FirstOrder
end
end

section
/-! unit: Foundation.Vorspiel.Quotient (from Vendor/Foundation/Vorspiel/Quotient.lean) -/


section

namespace Quotient
open Matrix
variable {α : Type*} [s : Setoid α] {β : Sort*}

@[elab_as_elim]
lemma inductionOnVec {n : ℕ} {φ : (Fin n → Quotient s) → Prop} (v : Fin n → Quotient s)
  (h : ∀ v : Fin n → α, φ (fun i => Quotient.mk s (v i))) : φ v :=
  Quotient.induction_on_pi v h

def liftVec : ∀ {n} (f : (Fin n → α) → β),
  (∀ v₁ v₂ : Fin n → α, (∀ n, v₁ n ≈ v₂ n) → f v₁ = f v₂) → (Fin n → Quotient s) → β
| 0,     f, _, _ => f ![]
| n + 1, f, h, v =>
  let ih : α → (Fin n → Quotient s) → β :=
    fun a v => liftVec (n := n) (fun v => f (a :> v))
      (fun v₁ v₂ hv => h (a :> v₁) (a :> v₂)
        (Fin.cases (by simp [cons_val_zero, Setoid.refl]) hv)) v
  Quot.liftOn (vecHead v) (ih · (vecTail v))
    (fun a b hab => by
      have : ∀ v, f (a :> v) = f (b :> v) :=
        fun v ↦ h _ _ (Fin.cases hab (by simp [cons_val_succ, Setoid.refl]))
      simp [this, ih])

@[simp] lemma liftVec_zero (f : (Fin 0 → α) → β) (h) (v : Fin 0 → Quotient s) :
    liftVec f h v = f ![] := rfl

lemma liftVec_mk {n} (f : (Fin n → α) → β) (h) (v : Fin n → α) :
    liftVec f h (Quotient.mk s ∘ v) = f v := by
  induction n with
  | zero => simp [liftVec, empty_eq]
  | succ n ih =>
    simp [liftVec]
    simpa using! ih (fun v' => f (vecHead v :> v'))
      (fun v₁ v₂ hv => h (vecHead v :> v₁) (vecHead v :> v₂) (Fin.cases (refl _) hv)) (vecTail v)

@[simp] lemma liftVec_mk₁ (f : (Fin 1 → α) → β) (h) (a : α) :
    liftVec f h ![Quotient.mk s a] = f ![a] := liftVec_mk f h ![a]

@[simp] lemma liftVec_mk₂ (f : (Fin 2 → α) → β) (h) (a₁ a₂ : α) :
    liftVec f h ![Quotient.mk s a₁, Quotient.mk s a₂] = f ![a₁, a₂] := liftVec_mk f h ![a₁, a₂]

end Quotient

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Eq (from Vendor/Foundation/FirstOrder/Tarski/Eq.lean) -/

section

namespace FFL

namespace FirstOrder

universe u v

variable {L : Language} {ξ : Type*} [Semiformula.Operator.Eq L]

namespace Tarski.Structure

namespace Eq

variable (L) (M : Type*) [Nonempty M] [Tarski.Structure L M]

@[simp] instance models_eq [Tarski.Structure.Eq L M] :
    M↓[L] ⊧* 𝗘𝗤 L := ⟨by
  intro φ h
  rcases h with (_ | _ | _ | _ | _) <;> simp [models_iff, Theory.Eq.funcExt, Theory.Eq.relExt]
  · simp [Function.comp_def]; grind
  · simp [Function.comp_def]; grind⟩

instance models_eqAxiom' [Tarski.Structure.Eq L M] : M↓[L] ⊧* 𝗘𝗤 L := models_eq _ _

variable {M}

def eqv (a b : M) : Prop := (@Semiformula.Operator.Eq.eq L _).val ![a, b]

variable {L}

variable [H : M↓[L] ⊧* 𝗘𝗤 L]

open Semiterm Theory Semiformula

lemma eqv_refl (a : M) : eqv L a a := by
  have : M↓[L] ⊧ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 0)])) := H.models _ (Theory.eqAxiom.refl (L := L))
  have : ∀ x : M, op(=)[L].val ![x, x] := by simpa [models_iff] using this
  exact this a

lemma eqv_symm {a b : M} : eqv L a b → eqv L b a := by
  have : M↓[L] ⊧ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))) := H.models _ (Theory.eqAxiom.symm (L := L))
  have : ∀ x y : M, op(=)[L].val ![x, y] → op(=)[L].val ![y, x] := by simpa [models_iff] using this
  exact this a b

lemma eqv_trans {a b c : M} : eqv L a b → eqv L b c → eqv L a c := by
  have : M↓[L] ⊧ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 0)])))))) := H.models _ (Theory.eqAxiom.trans (L := L))
  have : ∀ x y z : M, op(=)[L].val ![x, y] → op(=)[L].val ![y, z] → op(=)[L].val ![x, z] := by
    simpa [models_iff] using this
  exact this a b c

lemma eqv_funcExt {k} (f : L.Func k) {v w : Fin k → M} (h : ∀ i, eqv L (v i) (w i)) :
    eqv L (func f v) (func f w) := by
  have : M↓[L] ⊧ Eq.funcExt f := H.models _ (eqAxiom.funcExt f)
  have :
      ∀ m : Fin (k + k) → M,
      (∀ (i : Fin k), op(=)[L].val ![m (Fin.addCast k i), m (i.addNat k)]) →
        op(=)[L].val ![func f fun i ↦ m (Fin.addCast k i), func f fun i ↦ m (i.addNat k)] := by
    simpa [models_iff, Semiterm.val_func] using! this
  have := this (Matrix.vecAppend rfl v w)
    (fun i ↦ by simpa [Matrix.vecAppend_eq_ite, eqv] using h i)
  simpa [Semiterm.val_func, Matrix.vecAppend_eq_ite, eqv] using this

lemma eqv_relExt_aux {k} (r : L.Rel k) {v w : Fin k → M} (h : ∀ i, eqv L (v i) (w i)) :
    rel r v → rel r w := by
  have : M↓[L] ⊧ Eq.relExt r := H.models _ (eqAxiom.relExt r)
  have :
      ∀ m : Fin (k + k) → M,
      (∀ (i : Fin k), op(=)[L].val ![m (Fin.addCast k i), m (i.addNat k)]) →
        (rel r fun i ↦ m (Fin.addCast k i)) → rel r fun i ↦ m (i.addNat k) := by
    simpa [models_iff, Semiterm.val_func, eval_rel] using! this
  have := this (Matrix.vecAppend rfl v w)
    (fun i ↦ by simpa [Matrix.vecAppend_eq_ite, eqv] using h i)
  simpa [Semiterm.val_func, Matrix.vecAppend_eq_ite, eqv] using this

lemma eqv_relExt {k} (r : L.Rel k) {v w : Fin k → M} (h : ∀ i, eqv L (v i) (w i)) :
    rel r v ↔ rel r w := by
  constructor
  · exact eqv_relExt_aux r h
  · exact eqv_relExt_aux r (fun i => eqv_symm (h i))

lemma eqv_equivalence : Equivalence (eqv L (M := M)) where
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans

variable (L M)

def eqvSetoid : Setoid M := Setoid.mk (eqv L) eqv_equivalence

def QuotEq := Quotient (eqvSetoid L M)

variable {L M}

instance QuotEq.inhabited : Nonempty (QuotEq L M) := Nonempty.map (⟦·⟧) inferInstance

lemma of_eq_of {a b : M} : (⟦a⟧ : QuotEq L M) = ⟦b⟧ ↔ eqv L a b := Quotient.eq (r := eqvSetoid L M)

namespace QuotEq

def func ⦃k⦄ (f : L.Func k) (v : Fin k → QuotEq L M) : QuotEq L M :=
  Quotient.liftVec (s := eqvSetoid L M) (⟦Tarski.Structure.func f ·⟧)
    (fun _ _ hvw ↦ of_eq_of.mpr (eqv_funcExt f hvw)) v

def Rel ⦃k⦄ (r : L.Rel k) (v : Fin k → QuotEq L M) : Prop :=
  Quotient.liftVec (s := eqvSetoid L M) (Tarski.Structure.rel r)
    (fun _ _ hvw ↦ eq_iff_iff.mpr <| eqv_relExt r hvw) v

instance struc : Tarski.Structure L (QuotEq L M) where
  func := QuotEq.func
  rel := QuotEq.Rel

lemma funk_mk {k} (f : L.Func k) (v : Fin k → M) :
    Tarski.Structure.func (M := QuotEq L M) f (⟦v ·⟧) = ⟦Tarski.Structure.func f v⟧ :=
  Quotient.liftVec_mk (s := eqvSetoid L M) _ _ _

lemma rel_mk {k} (r : L.Rel k) (v : Fin k → M) :
    Tarski.Structure.rel (M := QuotEq L M) r (⟦v ·⟧) ↔ Tarski.Structure.rel r v :=
  of_eq <| Quotient.liftVec_mk (s := eqvSetoid L M) _ _ _

lemma funk_mk_of_eq {k} (f : L.Func k) {w : Fin k → QuotEq L M} {v : Fin k → M}
    (h : ∀ i, w i = ⟦v i⟧) :
    Tarski.Structure.func (M := QuotEq L M) f w = ⟦Tarski.Structure.func f v⟧ :=
  funext h ▸ funk_mk f v

lemma rel_mk_of_eq {k} (r : L.Rel k) {w : Fin k → QuotEq L M} {v : Fin k → M}
    (h : ∀ i, w i = ⟦v i⟧) :
    Tarski.Structure.rel (M := QuotEq L M) r w ↔ Tarski.Structure.rel r v :=
  funext h ▸ rel_mk r v

lemma val_mk {n : ℕ} {bv fv} (t : Semiterm L ξ n) :
    t.val (M := QuotEq L M) (⟦bv ·⟧) (⟦fv ·⟧) = ⟦t.val bv fv⟧ := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih => exact funk_mk_of_eq f ih

lemma eval_mk {n : ℕ} {bv fv} {φ : Semiformula L ξ n} :
    φ.Eval (M := QuotEq L M) (⟦bv ·⟧) (⟦fv ·⟧) ↔ φ.Eval bv fv := by
  induction φ using Semiformula.rec'
  case hall n φ ih =>
    constructor
    · intro h a; exact (ih (bv := a :> bv)).mp (by simp only [Matrix.comp_vecCons]; exact h ⟦a⟧)
    · intro h a;
      induction a using Quotient.ind with
      | _ a => have h2 := ih.mpr (h a); simp only [Matrix.comp_vecCons] at h2; exact h2
  case hexs n φ ih =>
    constructor
    · intro ⟨a, h⟩
      induction a using Quotient.ind with
      | _ a => exact ⟨a, (ih (bv := a :> bv)).mp (by simp only [Matrix.comp_vecCons]; exact h)⟩
    · intro ⟨a, h⟩; refine ⟨⟦a⟧, ?_⟩
      have h2 := ih.mpr h; simp only [Matrix.comp_vecCons] at h2; exact h2
  case _ => simp [*]
  case _ => simp [*]
  case hrel r v => exact rel_mk_of_eq r fun i ↦ val_mk (v i)
  case hnrel r v => exact not_congr (rel_mk_of_eq r fun i ↦ val_mk (v i))
  case _ => simp [*]
  case _ => simp [*]

lemma evalf_mk {fv} {φ : Formula L ξ} :
    φ.Evalf (M := QuotEq L M) (⟦fv ·⟧) ↔ φ.Evalf fv := by
  have h := eval_mk (bv := ![]) (fv := fv) (φ := φ)
  simp only [Matrix.empty_eq] at h; exact h

lemma models_iff {σ : Sentence L} : (QuotEq L M)↓[L] ⊧ σ ↔ M↓[L] ⊧ σ := by
  have h := eval_mk (M := M) (ξ := Empty) (φ := σ) (bv := ![]) (fv := Empty.elim)
  simp only [Empty.eq_elim, Matrix.empty_eq] at h; exact h

variable (L M)

lemma elementaryEquiv : QuotEq L M ≡ₑ[L] M := ⟨models_iff⟩

variable {L M}

set_option backward.isDefEq.respectTransparency false in
lemma rel_eq (a b : QuotEq L M) : op(=)[L].val (M := QuotEq L M) ![a, b] ↔ a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  rw [of_eq_of]; simp [eqv, Semiformula.Operator.val];
  simpa [Matrix.fun_eq_vec_two, Empty.eq_elim] using
    eval_mk (H := H) (bv := ![a, b]) (fv := Empty.elim) (φ := Semiformula.Operator.Eq.eq.sentence)

instance structureEq : Tarski.Structure.Eq L (QuotEq L M) := ⟨rel_eq⟩

end QuotEq

end Eq

end Tarski.Structure

/-- Consequence can be tested on equality structures when all models satisfy the equality axioms.
This is a routine consequence of the quotient-model construction. -/
lemma consequence_iff_eq_of_models_eq {T : Theory L}
    (hEq : ∀ (M : Type v) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧* T → M↓[L] ⊧* 𝗘𝗤 L)
    {σ : Sentence L} :
    T ⊨[Tarski.Struc.{v, u} L] σ ↔
      (∀ (M : Type v) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M],
        M↓[L] ⊧* T → M↓[L] ⊧ σ) := by
  simp only [consequence_iff, Nonempty.forall];
  constructor;
  · intro h M x s _ hM; exact h M x hM;
  · intro h M x s hM;
    have : Nonempty M := ⟨x⟩;
    have H : M↓[L] ⊧* 𝗘𝗤 L := hEq M hM;
    have e : Tarski.Structure.Eq.QuotEq L M ≡ₑ[L] M :=
      Tarski.Structure.Eq.QuotEq.elementaryEquiv L M;
    exact e.models.mp <| h (Tarski.Structure.Eq.QuotEq L M) ⟦x⟧ (e.modelsTheory.mpr hM);

/-- Satisfiability has an equality-structure witness when all models satisfy the equality axioms.
This is a routine consequence of the quotient-model construction. -/
lemma satisfiable_iff_eq_of_models_eq {T : Theory L}
    (hEq : ∀ (M : Type v) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧* T → M↓[L] ⊧* 𝗘𝗤 L) :
    Semantics.Satisfiable (Tarski.Struc.{v, u} L) T ↔
      (∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* T) := by
  simp only [satisfiable_iff, Nonempty.exists, exists_prop];
  constructor;
  · intro ⟨M, x, s, hM⟩;
    have : Nonempty M := ⟨x⟩;
    have H : M↓[L] ⊧* 𝗘𝗤 L := hEq M hM;
    have e : Tarski.Structure.Eq.QuotEq L M ≡ₑ[L] M :=
      Tarski.Structure.Eq.QuotEq.elementaryEquiv L M;
    exact
      ⟨Tarski.Structure.Eq.QuotEq L M, ⟦x⟧, inferInstance, inferInstance, e.modelsTheory.mpr hM⟩;
  · intro ⟨M, i, s, _, hM⟩; exact ⟨M, i, s, hM⟩;

namespace Semiformula

variable {M : Type*} [s : Tarski.Structure L M] [Tarski.Structure.Eq L M]

@[simp] lemma eval_existsUnique {n : ℕ} {e ε} {φ : Semiformula L ξ (n + 1)} :
    Eval (M := M) e ε (∃¹! φ) ↔ ∃! x, Eval (M := M) (x :> e) ε φ := by
  simp [existsUnique, Semiformula.eval_substs, Matrix.comp_vecCons'', ExistsUnique]
  simp [Function.comp_def]

end Semiformula

end FirstOrder

end FFL

end
end


