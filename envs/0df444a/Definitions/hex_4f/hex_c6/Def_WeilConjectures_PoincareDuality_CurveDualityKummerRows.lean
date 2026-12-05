-- Prove2me | Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows
-- name    : WeilConjectures_PoincareDuality_CurveDualityKummerRows
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:38.25121+00:00
-- url     : https://prove2.me/theorems/4fc6ceb1-d9c3-54ea-b6de-2bc7f616eb09
-- title:
--   Rows obtained from a short exact sequence and multiplication by n
-- statement:
--   For a short exact sequence $S$ in an abelian category: `scalar n` is multiplication by $n$; `W` the pullback of $S_2\to S_3$ along $n$; `Q` the cokernel of $n$ on $S_3$; `quotientRow`, `kernelRow`, `leftRow` the resulting short complexes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rows obtained from a short exact sequence and multiplication by n -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace WeilConjectures.PoincareDuality.KummerRows

variable {C : Type*} [Category* C] [Abelian C]

/-- Multiplication by `n` on `A`. -/
abbrev scalar (n : ℕ) (A : C) : A ⟶ A := n • 𝟙 A

private lemma scalar_naturality (n : ℕ) {A B : C} (f : A ⟶ B) :
    scalar n A ≫ f = f ≫ scalar n B :=
  WeilConjectures.Etale.ExtTors.nsmul_comm n f

variable (S : ShortComplex C) (n : ℕ)

/-- The pullback of `S.g` along multiplication by `n` on `S.X₃`. -/
abbrev W := pullback S.g (scalar n S.X₃)
/-- The cokernel of multiplication by `n` on `S.X₃`. -/
abbrev Q := cokernel (scalar n S.X₃)

/-- The map `S.X₂ ⟶ W S n` given by multiplication by `n` and `S.g`. -/
def toW : S.X₂ ⟶ W S n :=
  pullback.lift (scalar n S.X₂) S.g (scalar_naturality n S.g)

/-- The map `S.X₁ ⟶ W S n` given by `S.f` and zero. -/
private def fromLeft : S.X₁ ⟶ W S n :=
  pullback.lift S.f 0 (by rw [S.zero, zero_comp])

@[simp] theorem toW_fst : toW S n ≫ pullback.fst S.g (scalar n S.X₃) = scalar n S.X₂ :=
  pullback.lift_fst _ _ _

@[simp] theorem toW_snd : toW S n ≫ pullback.snd S.g (scalar n S.X₃) = S.g :=
  pullback.lift_snd _ _ _

/-- The short complex `S.X₁ ⟶ W S n ⟶ S.X₃`. -/
private abbrev leftRow : ShortComplex C :=
  ShortComplex.mk (fromLeft S n) (pullback.snd S.g (scalar n S.X₃)) (pullback.lift_snd _ _ _)

/-- The composite `S.X₂ ⟶ S.X₃ ⟶ Q S n`. -/
abbrev divMod : S.X₂ ⟶ Q S n := S.g ≫ cokernel.π (scalar n S.X₃)

/-- The short complex `W S n ⟶ S.X₂ ⟶ Q S n`. -/
abbrev quotientRow : ShortComplex C :=
  ShortComplex.mk (pullback.fst S.g (scalar n S.X₃)) (divMod S n) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, cokernel.condition, comp_zero])

variable {M : C} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)

/-- The short complex `M ⟶ S.X₂ ⟶ W S n`. -/
abbrev kernelRow : ShortComplex C :=
  ShortComplex.mk (a ≫ S.f) (toW S n) (by
    apply pullback.hom_ext
    · simp only [Category.assoc, toW_fst, ← scalar_naturality n S.f, reassoc_of% ha,
        zero_comp, zero_comp]
    · simp only [Category.assoc, toW_snd, S.zero, comp_zero, zero_comp])

end WeilConjectures.PoincareDuality.KummerRows


