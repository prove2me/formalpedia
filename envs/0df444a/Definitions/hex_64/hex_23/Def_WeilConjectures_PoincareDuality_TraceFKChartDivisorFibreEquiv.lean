-- Prove2me | Definitions.hex_64.hex_23.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibreEquiv
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorFibreEquiv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:19.616261+00:00
-- url     : https://prove2.me/theorems/64231f76-65f4-5416-a02f-f1baa3941618
-- title:
--   Fibres of the point map
-- statement:
--   `chartDivisorFibreEquiv`: the fibre of `chartDivisorPointMap` over $y$ is the fibre of $f$ over $y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibres of the point map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in

/-- The fibre of the point map over `y` is the fibre of `f` over `y`. -/
def chartDivisorFibreEquiv (V : Y.Etale) (y : (etalePt (kPts cY)).obj V) :
    FibPt f (y.1 ≫ V.hom) ≃ {z // chartDivisorPointMap f cX cY hf V z = y} where
  toFun t := ⟨chartDivisorPointLift f cX cY hf V y t, chartDivisorPointLift_map f cX cY hf V y t⟩
  invFun z := ⟨z.1.1 ≫ pullback.snd V.hom f, by
    have hz : z.1.1 ≫ pullback.fst V.hom f = y.1 := congrArg Subtype.val z.2
    exact (Category.assoc _ _ _).trans
      ((congrArg (z.1.1 ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.hom) hz)))⟩
  left_inv t := Subtype.ext (fibLift_snd f (y.1 ≫ V.hom) y.1 rfl t)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply pullback.hom_ext
    · have hz : z.1.1 ≫ pullback.fst V.hom f = y.1 :=
        congrArg (fun w : (etalePt (kPts cY)).obj V ↦ w.1) z.2
      exact (fibLift_fst f (y.1 ≫ V.hom) y.1 rfl _).trans hz.symm
    · exact fibLift_snd f (y.1 ≫ V.hom) y.1 rfl _

end WeilConjectures.PoincareDuality.TraceFK


