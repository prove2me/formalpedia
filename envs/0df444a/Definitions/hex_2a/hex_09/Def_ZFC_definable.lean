-- Prove2me | Definitions.hex_2a.hex_09.Def_ZFC_definable
-- name    : ZFC_definable
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:20:34.56608+00:00
-- url     : https://prove2.me/theorems/2a094316-419e-5dc2-90ee-c86c06deb561
-- title:
--   Definable functions on ZFC sets
-- statement:
--   The definability framework: a function $f : (\mathrm{Fin}\ n \to \mathsf{ZFC}) \to \mathsf{ZFC}$ is **definable** (class `Definable`) when it is the image of an $n$-ary pre-set function, with unary/binary abbreviations, composition instances, and the lemmas showing definable functions respect equivalence (`out_equiv`). In the `Classical` namespace, `allZFSetDefinable` shows every function is *classically* definable — the bridge that lets arbitrary Lean functions be used in image/map.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.ZFC.PSet
import Definitions.hex_67.hex_81.Def_ZFC_core

/-!
# Definable functions on ZFC sets

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

/-- A set function is "definable" if it is the image of some n-ary `PSet`
  function. This isn't exactly definability, but is useful as a sufficient
  condition for functions that have a computable image. -/
class Definable (n) (f : (Fin n → ZFC.{u}) → ZFC.{u}) where
  /-- Turns a definable function into an n-ary `PSet` function. -/
  out : (Fin n → PSet.{u}) → PSet.{u}
  /-- A set function `f` is the image of `Definable.out f`. -/
  mk_out xs : mk (out xs) = f (mk <| xs ·) := by simp

attribute [simp] Definable.mk_out

/-- An abbrev of `ZFC.Definable` for unary functions. -/
abbrev Definable₁ (f : ZFC.{u} → ZFC.{u}) := Definable 1 (fun s ↦ f (s 0))

/-- A simpler constructor for `ZFC.Definable₁`. -/
abbrev Definable₁.mk {f : ZFC.{u} → ZFC.{u}}
    (out : PSet.{u} → PSet.{u}) (mk_out : ∀ x, ⟦out x⟧ = f ⟦x⟧) :
    Definable₁ f where
  out xs := out (xs 0)
  mk_out xs := mk_out (xs 0)

/-- Turns a unary definable function into a unary `PSet` function. -/
abbrev Definable₁.out (f : ZFC.{u} → ZFC.{u}) [Definable₁ f] :
    PSet.{u} → PSet.{u} :=
  fun x ↦ Definable.out (fun s ↦ f (s 0)) ![x]

lemma Definable₁.mk_out {f : ZFC.{u} → ZFC.{u}} [Definable₁ f]
    {x : PSet} :
    .mk (out f x) = f (.mk x) :=
  Definable.mk_out ![x]

/-- An abbrev of `ZFC.Definable` for binary functions. -/
abbrev Definable₂ (f : ZFC.{u} → ZFC.{u} → ZFC.{u}) := Definable 2 (fun s ↦ f (s 0) (s 1))

/-- A simpler constructor for `ZFC.Definable₂`. -/
abbrev Definable₂.mk {f : ZFC.{u} → ZFC.{u} → ZFC.{u}}
    (out : PSet.{u} → PSet.{u} → PSet.{u}) (mk_out : ∀ x y, ⟦out x y⟧ = f ⟦x⟧ ⟦y⟧) :
    Definable₂ f where
  out xs := out (xs 0) (xs 1)
  mk_out xs := mk_out (xs 0) (xs 1)

/-- Turns a binary definable function into a binary `PSet` function. -/
abbrev Definable₂.out (f : ZFC.{u} → ZFC.{u} → ZFC.{u}) [Definable₂ f] :
    PSet.{u} → PSet.{u} → PSet.{u} :=
  fun x y ↦ Definable.out (fun s ↦ f (s 0) (s 1)) ![x, y]

lemma Definable₂.mk_out {f : ZFC.{u} → ZFC.{u} → ZFC.{u}} [Definable₂ f]
    {x y : PSet} :
    .mk (out f x y) = f (.mk x) (.mk y) :=
  Definable.mk_out ![x, y]

instance (f) [Definable₁ f] (n g) [Definable n g] :
    Definable n (fun s ↦ f (g s)) where
  out xs := Definable₁.out f (Definable.out g xs)

instance (f) [Definable₂ f] (n g₁ g₂) [Definable n g₁] [Definable n g₂] :
    Definable n (fun s ↦ f (g₁ s) (g₂ s)) where
  out xs := Definable₂.out f (Definable.out g₁ xs) (Definable.out g₂ xs)

instance (n) (i) : Definable n (fun s ↦ s i) where
  out s := s i

lemma Definable.out_equiv {n} (f : (Fin n → ZFC.{u}) → ZFC.{u}) [Definable n f]
    {xs ys : Fin n → PSet} (h : ∀ i, xs i ≈ ys i) :
    out f xs ≈ out f ys := by
  rw [← Quotient.eq_iff_equiv, mk_eq, mk_eq, mk_out, mk_out]
  exact congrArg _ (funext fun i ↦ Quotient.sound (h i))

lemma Definable₁.out_equiv (f : ZFC.{u} → ZFC.{u}) [Definable₁ f]
    {x y : PSet} (h : x ≈ y) :
    out f x ≈ out f y :=
  Definable.out_equiv _ (by simp [h])

lemma Definable₂.out_equiv (f : ZFC.{u} → ZFC.{u} → ZFC.{u}) [Definable₂ f]
    {x₁ y₁ x₂ y₂ : PSet} (h₁ : x₁ ≈ y₁) (h₂ : x₂ ≈ y₂) :
    out f x₁ x₂ ≈ out f y₁ y₂ :=
  Definable.out_equiv _ (by simp [Fin.forall_fin_succ, h₁, h₂])

end ZFC

namespace Classical

open PSet ZFC

/-- All functions are classically definable. -/
@[instance_reducible]
noncomputable def allZFSetDefinable {n : Nat} (F : (Fin n → ZFC.{u}) → ZFC.{u}) :
    Definable n F where
  out xs := (F (mk <| xs ·)).out

end Classical


