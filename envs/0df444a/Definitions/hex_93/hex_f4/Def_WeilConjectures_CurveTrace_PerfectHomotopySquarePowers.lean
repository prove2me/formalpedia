-- Prove2me | Definitions.hex_93.hex_f4.Def_WeilConjectures_CurveTrace_PerfectHomotopySquarePowers
-- name    : WeilConjectures_CurveTrace_PerfectHomotopySquarePowers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:53.823202+00:00
-- url     : https://prove2.me/theorems/93f47520-edb9-5985-b46b-b0e2ee9cd7f1
-- title:
--   Commutative squares with endomorphisms, strict or up to homotopy, persist for all powers
-- statement:
--   - In a category, if $af=fb$ for endomorphisms $a$ of $X$, $b$ of $Y$ and $f:X\to Y$, then $a^rf=fb^r$ for all $r\in\mathbb N$.
--   - For homological complexes in a preadditive category, a homotopy between $af$ and $fb$ gives a homotopy between $a^rf$ and $fb^r$ (`homotopy_square_pow`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.HomotopyCategory

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Commutative squares with endomorphisms, strict or up to homotopy, persist for all powers -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

theorem end_square_pow {C : Type*} [Category* C] {X Y : C}
    (f : X ⟶ Y) (a : End X) (b : End Y) (h : a ≫ f = f ≫ b) (r : ℕ) :
    (a ^ r) ≫ f = f ≫ (b ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [pow_succ, End.mul_def, Category.assoc]
      rw [ih, ← Category.assoc a f, h, Category.assoc]

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} {c : ComplexShape I}
  {P Q : HomologicalComplex C c} (f : P ⟶ Q) (a : End P) (b : End Q)

/-- A homotopy `a ≫ f ∼ f ≫ b` gives a homotopy `a ^ r ≫ f ∼ f ≫ b ^ r`. -/
def homotopy_square_pow (h : Homotopy (a ≫ f) (f ≫ b)) (r : ℕ) :
    Homotopy ((a ^ r) ≫ f) (f ≫ (b ^ r)) := by
  apply HomotopyCategory.homotopyOfEq
  let T := HomotopyCategory.quotient C c
  have hm := HomotopyCategory.eq_of_homotopy _ _ h
  simp only [Functor.map_comp] at hm
  have hA : T.map (a ^ r) = (T.mapEnd P a) ^ r := (T.mapEnd P).map_pow a r
  have hB : T.map (b ^ r) = (T.mapEnd Q b) ^ r := (T.mapEnd Q).map_pow b r
  change T.map ((a ^ r) ≫ f) = T.map (f ≫ (b ^ r))
  simp only [Functor.map_comp, hA, hB]
  exact end_square_pow (T.map f) (T.mapEnd P a) (T.mapEnd Q b) hm r

end WeilConjectures.CurveTrace


