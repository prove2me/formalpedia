-- Prove2me | Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
-- name    : WeilConjectures_Etale_RelativeChartAtHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:50:11.763697+00:00
-- url     : https://prove2.me/theorems/56f50d01-0028-572f-81a8-f3b44df7cefd
-- title:
--   The chart trace over a base $A$, for a chart over a given map
-- statement:
--   `relativeChartAt` is `relativeChartTopLevels` for a chart $u:X\to\mathbb A^d_A$ lying over a given $f:X\to\operatorname{Spec}A$, with the model $c$ of $f$ transported along $f=u\circ(\mathbb A^d_A\to\operatorname{Spec}A)$.\n\n`relativeChartAt` is the top-degree trace $R^{2d}(c)_!\Lambda_{X,\nu}\to\Lambda_{\operatorname{Spec}A,\nu}$ attached to a quasi-finite flat chart $u:X\to\mathbb A^d_A$ over $f$, with a finite model of $u$, a model $C$ of $\mathbb A^d_A$ and a model $c$ of $f$, all with locally projective proper parts.
--
--   **Formalization Note.** This bundle holds only this transport; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_f8.Def_WeilConjectures_Etale_RelativeChartTopLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The chart trace over a base $A$, for a chart over a given map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top-degree trace `R^{2d}(c)_! Λ_ν ⟶ Λ_ν` of a quasi-finite flat chart `u` over `f`, i.e. `relativeChartTopLevels` with the model `c` transported along `u ≫ (𝔸^d_A → Spec A) = f`. -/
def relativeChartAt (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ X ⋙ higher c (2 * d) ⟶ CurveTr.Dsh ℓ (Spec (.of A)) :=
  relativeChartTopLevels ℓ hℓ A d u a ha C hC { P := c.P, j := c.j, p := c.p, fac := by rw [c.fac, hf] } hc

end WeilConjectures.Etale


