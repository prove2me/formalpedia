-- Prove2me | Definitions.hex_f6.hex_b7.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupportHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveSupportHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:59.350433+00:00
-- url     : https://prove2.me/theorems/f6b73578-4030-5c2f-82ae-f74e30d416a0
-- title:
--   Generically zero sections vanish near the generic point
-- statement:
--   If `GenericZero X R`, then for every section $a$ of $R$ over an étale $V$ and every $p\in V$ over the generic point, $a$ vanishes on an étale neighbourhood of $p$ (`exists_nbhd_eq_zero_generic`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a8.hex_89.Thm_WeilConjectures_TraceFormula_Finiteness_exists_comp_genericMap
import Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generically zero sections vanish near the generic point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] Curve.rightAlg Curve.genericField

variable {R : SmallEtaleAbelianSheaf X}

theorem exists_nbhd_eq_zero_generic (hR : GenericZero X R) (V : X.Etale)
    (a : ToType (R.obj.obj (op V))) (p : V.left) (hp : V.hom p = genericPoint X) :
    ∃ (W : X.Etale) (f : W ⟶ V), p ∈ Set.range f.left ∧ R.obj.map f.op a = 0 := by
  let u := geomPt V.left p
  obtain ⟨ξ, hξ⟩ := exists_comp_genericMap (X := X) (u ≫ V.hom)
    (by rw [Scheme.Hom.comp_apply, geomPt_default]; exact hp)
  let x : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj V := Over.homMk u hξ.symm
  obtain ⟨W, f, w, hw, h⟩ := exists_eq_zero_of_genericZero hR ξ x a
  let wl : Spec (CommRingCat.of (SeparableClosure (V.left.residueField p))) ⟶ W.left := w.left
  refine ⟨W, f, ⟨wl default, ?_⟩, h⟩
  have : wl ≫ f.left = u := congrArg (fun z ↦ z.left) hw
  rw [← Scheme.Hom.comp_apply, this, geomPt_default]

end WeilConjectures.TraceFormula.Finiteness


