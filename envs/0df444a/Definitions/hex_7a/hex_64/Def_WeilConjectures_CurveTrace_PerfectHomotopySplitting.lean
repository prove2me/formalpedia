-- Prove2me | Definitions.hex_7a.hex_64.Def_WeilConjectures_CurveTrace_PerfectHomotopySplitting
-- name    : WeilConjectures_CurveTrace_PerfectHomotopySplitting
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:53.170454+00:00
-- url     : https://prove2.me/theorems/7a64e87f-0eab-5eb1-9cab-6639a6702972
-- title:
--   Splitting an idempotent chain map homotopic to the identity
-- statement:
--   - In an abelian category, an idempotent chain map $p$ of a homological complex $K$ that is homotopic to the identity splits: there are a complex $L$ and a homotopy equivalence $e:L\simeq K$ with $e\,e^{-1}=1_L$ and $e^{-1}e=p$ (composition left to right).
--   - For modules over a ring $R$ and maps $i:B\to D$, $r:D\to B$ with $ir=1_B$, `splitRangeEquiv` identifies $B$ with the range of the idempotent $ri$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Idempotents.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Splitting an idempotent chain map homotopic to the identity -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} (c : ComplexShape ι) (K : HomologicalComplex C c)

theorem exists_homotopy_split (p : K ⟶ K) (hp : p ≫ p = p) (h : Homotopy p (𝟙 K)) :
    ∃ (L : HomologicalComplex C c) (e : HomotopyEquiv L K),
      e.hom ≫ e.inv = 𝟙 L ∧ e.inv ≫ e.hom = p := by
  obtain ⟨L, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split K p hp
  exact ⟨L, ⟨i, r, Homotopy.ofEq hi, hr ▸ h⟩, hi, hr⟩

variable {R : Type} [Ring R] (B D : ModuleCat.{1} R)
  (i : B ⟶ D) (r : D ⟶ B) (hi : i ≫ r = 𝟙 B)

/-- `B ≃ₗ[R] range (r ≫ i)` for a retraction `i ≫ r = 𝟙 B`. -/
def splitRangeEquiv : B ≃ₗ[R] (r ≫ i).hom.range := by
  let f : B →ₗ[R] (r ≫ i).hom.range := i.hom.codRestrict _ (fun x =>
    ⟨i x, by
      change i (r (i x)) = i x
      have hx : r (i x) = x := congrArg (fun t : B ⟶ B => t x) hi
      rw [hx]⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    have hxy' : i x = i y := congrArg Subtype.val hxy
    have h := congrArg r hxy'
    have hx : r (i x) = x := congrArg (fun t : B ⟶ B => t x) hi
    have hy : r (i y) = y := congrArg (fun t : B ⟶ B => t y) hi
    rwa [hx, hy] at h
  · rintro ⟨x, y, rfl⟩
    exact ⟨r y, rfl⟩

end WeilConjectures.CurveTrace


