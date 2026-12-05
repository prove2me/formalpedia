-- Prove2me | Definitions.hex_6e.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKChartNormKummer
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormKummer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:59:13.83203+00:00
-- url     : https://prove2.me/theorems/6eb098f6-5a6e-5a46-87de-d45866637d89
-- title:
--   The norm on the Kummer sequence
-- statement:
--   `chartNormMu`: the norm $f_*\mu_n\to\mu_n$; `chartNormKummer`: the induced map from $f_*$ of the Kummer sequence of $X$ to that of $Y$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.3 and the diagram before it, p. 136 (PDF p. 152): the norm on the Kummer sequence, and cl(N(L)) = S(cl(L)) for a finite flat morphism. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm on the Kummer sequence -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [IsLocallyNoetherian Y]

private theorem chartNormGm_nsmul (n : ℕ) :
    (smallEtalePushforward f).map (n • 𝟙 (Gm X)) ≫ chartNormGm f =
      chartNormGm f ≫ (n • 𝟙 (Gm Y)) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]

/-- The norm `f_* μ_n ⟶ μ_n`. -/
def chartNormMu (n : ℕ) : (smallEtalePushforward f).obj (mu X n) ⟶ mu Y n :=
  kernel.lift _ ((smallEtalePushforward f).map (kernel.ι (n • 𝟙 (Gm X))) ≫ chartNormGm f) (by
    rw [Category.assoc, ← chartNormGm_nsmul, ← Functor.map_comp_assoc,
      kernel.condition, Functor.map_zero, zero_comp])

/-- The map from `f_*` of the Kummer sequence of `X` to that of `Y` given by the norm. -/
def chartNormKummer (n : ℕ) :
    (Kummer.shortComplex X n).map (smallEtalePushforward f) ⟶ Kummer.shortComplex Y n where
  τ₁ := chartNormMu f n
  τ₂ := chartNormGm f
  τ₃ := chartNormGm f
  comm₁₂ := by
    change chartNormMu f n ≫ kernel.ι (n • 𝟙 (Gm Y)) =
      (smallEtalePushforward f).map (kernel.ι (n • 𝟙 (Gm X))) ≫ chartNormGm f
    exact kernel.lift_ι _ _ _
  comm₂₃ := (chartNormGm_nsmul f n).symm

@[simp] theorem chartNormKummer_first (n : ℕ) :
    (chartNormKummer f n).τ₁ = chartNormMu f n := rfl

@[simp] theorem chartNormKummer_third (n : ℕ) :
    (chartNormKummer f n).τ₃ = chartNormGm f := rfl

end WeilConjectures.PoincareDuality.TraceFK


