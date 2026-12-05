-- Prove2me | Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
-- name    : WeilConjectures_Etale_ChartLineAtHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:15:43.623721+00:00
-- url     : https://prove2.me/theorems/6b98f759-a3e2-595d-8ef9-fbead8591978
-- title:
--   The chart trace over the affine line, for a chart over a given map
-- statement:
--   `chartLineAt` is `chartLineTopLevels` for a chart $u:X\to\mathbb A^1_B$ lying over a given $x:X\to\operatorname{Spec}B$, with the model of $x$ transported along $u\circ(\mathbb A^1_B\to\operatorname{Spec}B)=x$.\n\n`chartLineAt ℓ hℓ B u a ha hx c hc` is the top-degree trace $R^2(c)_!\Lambda_{X,\nu}\to\Lambda_{\operatorname{Spec}B,\nu}$ attached to a quasi-finite flat chart $u:X\to\mathbb A^1_B$ over $x:X\to\operatorname{Spec}B$, with a finite model $a$ of $u$ and a model $c$ of $x$ (both locally projective over $K$).
--
--   **Formalization Note.** This bundle holds only this transport; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.9, pp. 139–140; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_f8.Def_WeilConjectures_Etale_ChartLineTopLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The chart trace over the affine line, for a chart over a given map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- `chartLineTopLevels` with the model `c` of `x` transported along `u ≫ (𝔸¹_B → Spec B) = x`. -/
def chartLineAt (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial B)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    {x : X ⟶ Spec (.of B)} (hx : u ≫ (P1.ιU B ≫ P1.π B) = x)
    (c : Model x) (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ X ⋙ higher c (2 * 1) ⟶ CurveTr.Dsh ℓ (Spec (.of B)) :=
  chartLineTopLevels ℓ hℓ B u a ha { P := c.P, j := c.j, p := c.p, fac := by rw [c.fac, hx] } hc

end WeilConjectures.Etale


