-- Prove2me | Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
-- name    : WeilConjectures_Etale_EtaleChartAtHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:50:09.611456+00:00
-- url     : https://prove2.me/theorems/bbb48969-af0d-5394-9825-9c778dda926b
-- title:
--   The étale chart trace over a base $A$, for a chart over a given map
-- statement:
--   `etaleChartAt` is `etaleChartTopLevels` with the model $c$ of the composite $\mathbb A^e_{A'}\to\operatorname{Spec}A'\to\operatorname{Spec}A$ transported along an equality of maps, and the degree $2(0+e)$ rewritten as $2e$.\n\n**Formalization Note.** This bundle holds only this transport; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_38.Def_WeilConjectures_Etale_EtaleChartTopLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale chart trace over a base $A$, for a chart over a given map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- `etaleChartTopLevels` for a model of a given map equal to `𝔸^e_{A'} → Spec A' → Spec A`, with the degree rewritten. -/
def etaleChartAt (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher c (2 * e) ⟶
      CurveTr.Dsh ℓ (Spec (.of A)) :=
  eqToHom (by rw [Nat.zero_add]) ≫
    etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC'
      { P := c.P, j := c.j, p := c.p, fac := by rw [c.fac, hf] } hc

end WeilConjectures.Etale


