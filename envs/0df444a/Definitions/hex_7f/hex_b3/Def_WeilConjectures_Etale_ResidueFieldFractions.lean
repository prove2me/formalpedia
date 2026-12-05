-- Prove2me | Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
-- name    : WeilConjectures_Etale_ResidueFieldFractions
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:59:53.560855+00:00
-- url     : https://prove2.me/theorems/7fb30d92-83df-5cf2-8343-19ea2e556ece
-- title:
--   Elements of a residue field as fractions
-- statement:
--   Let $B$ be a commutative ring and $\mathfrak p$ a prime ideal. Every element $y$ of the residue field $\kappa(\mathfrak p)$ is a fraction of images of elements of $B$: there are $a,b\in B$ with $\bar b\ne0$ and $y\,\bar b=\bar a$ in $\kappa(\mathfrak p)$.
--
--   This bundle contains only this lemma.
-- source:
--   Elementary commutative algebra; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elements of a residue field as fractions -/

open TensorProduct

namespace WeilConjectures.Etale

universe u

lemma exists_mul_algebraMap_eq {B : Type*} [CommRing B] (p : Ideal B) [p.IsPrime]
    (y : p.ResidueField) :
    ∃ a b : B, algebraMap B p.ResidueField b ≠ 0 ∧
      y * algebraMap B p.ResidueField b = algebraMap B p.ResidueField a := by
  obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B ⧸ p) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hq : ∀ c : B, algebraMap B p.ResidueField c =
      algebraMap (B ⧸ p) p.ResidueField (Ideal.Quotient.mk p c) := fun c ↦
    IsScalarTower.algebraMap_apply B (B ⧸ p) p.ResidueField c
  have hb : algebraMap (B ⧸ p) p.ResidueField (Ideal.Quotient.mk p b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  exact ⟨a, b, by rw [hq]; exact hb, by rw [hq, hq, div_mul_cancel₀ _ hb]⟩

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end WeilConjectures.Etale


