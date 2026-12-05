-- Prove2me | Definitions.hex_c0.hex_2d.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiniteDiagonal
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiniteDiagonal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:01.272161+00:00
-- url     : https://prove2.me/theorems/c02da0ef-ef11-5860-84f2-9b5da9bacbe8
-- title:
--   Terms of the total complex of a bicomplex bounded below in both directions are finite direct sums
-- statement:
--   For integers $a,b,q$, `ActiveDiagonal a b q` is the finite set of pairs $(i,j)$ with $i+j=q$, $i\ge a$, $j\ge b$ (instances `activeDiagonal_finite`, `activeDiagonal_fintype`). For a bicomplex $B$ whose terms $B^{i,j}$ vanish when $i<a$ or $j<b$, `totalFiniteDiagonalIso` identifies the degree-$q$ term of its total complex with the finite biproduct $\bigoplus_{(i,j)}B^{i,j}$ (`activeDiagonalFamily`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Terms of the total complex of a bicomplex bounded below in both directions are finite direct sums -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The pairs `(i, j)` with `i + j = q`, `a ≤ i`, `b ≤ j`. -/
def ActiveDiagonal (a b q : ℤ) :=
  {ij : ℤ × ℤ // ij.1 + ij.2 = q ∧ a ≤ ij.1 ∧ b ≤ ij.2}

/-- `ActiveDiagonal a b q` is finite. -/
instance activeDiagonal_finite (a b q : ℤ) : Finite (ActiveDiagonal a b q) := by
  let f : ActiveDiagonal a b q → Set.Icc a (q - b) := fun d =>
    ⟨d.val.1, d.property.2.1, by have hd := d.property; omega⟩
  apply Finite.of_injective f
  intro d e h
  have heq : d.val.1 = e.val.1 := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext heq
  have hd := d.property.1
  have he := e.property.1
  omega

/-- `ActiveDiagonal a b q` as a `Fintype`. -/
noncomputable instance activeDiagonal_fintype (a b q : ℤ) :
    Fintype (ActiveDiagonal a b q) := Fintype.ofFinite _

universe u v
variable {C : Type u} [CategoryTheory.Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C]
  (B : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)] (a b q : ℤ)

/-- The term `B^{i,j}` indexed by an element of `ActiveDiagonal a b q`. -/
abbrev activeDiagonalFamily (d : ActiveDiagonal a b q) : C := (B.X d.val.1).X d.val.2

/-- The degree-`q` term of the total complex of a bicomplex bounded below in both directions, as a finite biproduct. -/
def totalFiniteDiagonalIso
    (hvanish : ∀ i j : ℤ, i < a ∨ j < b → IsZero ((B.X i).X j)) :
    (B.total (ComplexShape.up ℤ)).X q ≅ ⨁ activeDiagonalFamily B a b q := by
  classical
  let f : ∀ (i j : ℤ), i + j = q →
      ((B.X i).X j ⟶ ⨁ activeDiagonalFamily B a b q) := fun i j hij =>
    if h : a ≤ i ∧ b ≤ j then biproduct.ι (activeDiagonalFamily B a b q) ⟨(i, j), hij, h⟩ else 0
  refine ⟨B.totalDesc f,
    biproduct.desc (fun d : ActiveDiagonal a b q =>
      B.ιTotal (ComplexShape.up ℤ) d.val.1 d.val.2 q d.property.1), ?_, ?_⟩
  · apply HomologicalComplex₂.total.hom_ext (K := B)
    intro i j hij
    change i + j = q at hij
    rw [HomologicalComplex₂.ι_totalDesc_assoc]
    by_cases h : a ≤ i ∧ b ≤ j
    · simp only [f, dif_pos h, biproduct.ι_desc, Category.comp_id]
    · exact (hvanish i j (by omega)).eq_of_src _ _
  · apply biproduct.hom_ext'
    intro d
    simp only [biproduct.ι_desc_assoc, HomologicalComplex₂.ι_totalDesc, Category.comp_id]
    dsimp only [f]
    rw [dif_pos d.property.2]
    congr 1

end WeilConjectures.CurveTrace.CoefficientComplex


