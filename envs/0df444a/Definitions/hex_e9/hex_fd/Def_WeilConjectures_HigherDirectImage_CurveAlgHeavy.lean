-- Prove2me | Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveAlgHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:44.011694+00:00
-- url     : https://prove2.me/theorems/e9fd006c-1398-57f8-afd5-02586f1e807a
-- title:
--   $\bar\kappa_{\bar t}$ is algebraic over the image of $O^{sh}_{\bar s}$
-- statement:
--   Every element of $\bar\kappa_{\bar t}$ is a root of a nonzero polynomial with coefficients in the image of `rhoT`: $O^{sh}_{\bar s}\to\bar\kappa_{\bar t}$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic` and `WeilConjectures.HigherDirectImage.Curve.kap_algebraic` (imported as statements).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.5 (tag 00UW), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_6a.hex_53.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_isAlgebraic
import Theorems.hex_4b.hex_63.Thm_WeilConjectures_HigherDirectImage_Curve_kap_algebraic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\bar\kappa_{\bar t}$ is algebraic over the image of $O^{sh}_{\bar s}$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A]
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}

variable (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

theorem rhoT_algebraic :
    ∀ x : AlgebraicClosure (kap t), ∃ q : Polynomial (OSh s),
      q.map (rhoT α).hom ≠ 0 ∧ (q.map (rhoT α).hom).eval x = 0 := by
  intro x
  obtain ⟨q, hq, hqx⟩ := WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic (phiKap t) (WeilConjectures.HigherDirectImage.Curve.kap_algebraic t) x
  refine ⟨q.map (algebraMap A (OSh s)), ?_⟩
  rw [Polynomial.map_map, rhoT_comp_algebraMap]
  exact ⟨hq, hqx⟩

end WeilConjectures.HigherDirectImage.Curve


