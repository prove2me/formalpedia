-- Prove2me | Definitions.hex_2e.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineInfinityEquation
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineInfinityEquation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:57.898169+00:00
-- url     : https://prove2.me/theorems/2e05849a-ae2c-5f6a-b5f1-45f0c96243ab
-- title:
--   The section at infinity
-- statement:
--   The section at infinity of $\mathbb P^1_A$ lies in the second chart, where it is cut out by the coordinate.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The section at infinity -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.P1Coherent (chartΓIso)
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.TraceFormula.Finiteness (infι)
open WeilConjectures.HigherDirectImage.Curve (secEval)

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

theorem infinity_in_opV : ⊤ ≤ infι A ⁻¹ᵁ opV A := by
  intro x _
  change (infι A) x ∈ opV A
  exact ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A))) x, trivial, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem lineCoordinate_eval :
    (secEval (infι A) (opV A) (infinity_in_opV A)).comp (ψV A).hom =
      Polynomial.evalRingHom 0 := by
  let ε := CommRingCat.ofHom (Polynomial.evalRingHom (0 : A))
  let i := P1.ιV A
  let e := Scheme.ΓSpecIso (.of A)
  have h :
      (infι A).appLE (opV A) ⊤ (infinity_in_opV A) =
        (i.appIso ⊤).hom ≫ (Spec.map ε).appTop := by
    rw [i.appIso_hom', ← P1Coherent.appLE_top_top (Spec.map ε) le_top,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  have hh : ψV A ≫ (infι A).appLE (opV A) ⊤ (infinity_in_opV A) ≫ e.hom = ε := by
    rw [h, ψV, chartΓIso, Iso.trans_inv]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    rw [Scheme.ΓSpecIso_naturality ε, Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom hh

theorem ker_lineCoordinate :
    RingHom.ker (secEval (infι A) (opV A) (infinity_in_opV A)) =
      Ideal.span {ψV A Polynomial.X} := by
  let p := (ψV A).hom
  let e := secEval (infι A) (opV A) (infinity_in_opV A)
  have hs : Function.Surjective p := (ConcreteCategory.bijective_of_isIso (ψV A)).surjective
  have hker : (RingHom.ker (Polynomial.evalRingHom (0 : A))).map p = RingHom.ker e := by
    rw [← lineCoordinate_eval A, ← RingHom.comap_ker, Ideal.map_comap_of_surjective _ hs]
  rw [← hker, Polynomial.ker_evalRingHom, map_zero, sub_zero, Ideal.map_span, Set.image_singleton]

end WeilConjectures.PoincareDuality.TraceFK


