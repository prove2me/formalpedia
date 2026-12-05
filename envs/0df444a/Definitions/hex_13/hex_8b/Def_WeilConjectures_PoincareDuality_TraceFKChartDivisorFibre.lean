-- Prove2me | Definitions.hex_13.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:00.398582+00:00
-- url     : https://prove2.me/theorems/138b10a9-ce7e-55ce-bd2b-8bd0cd22051d
-- title:
--   Rational points above a point of a chart
-- statement:
--   `chartDivisorPointMap`: rational points of the base change map to rational points of $V$; `chartDivisorPointLift` lifts a point of a fibre.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_CurveDivisors
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rational points above a point of a chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in

/-- Rational points of the base change of `V` map to rational points of `V`. -/
def chartDivisorPointMap (V : Y.Etale) :
    (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → (etalePt (kPts cY)).obj V :=
  fun z ↦ ⟨z.1 ≫ pullback.fst V.hom f, by
    let p : ((smallEtaleBaseChange f).obj V).left ⟶ V.left := pullback.fst V.hom f
    let q : ((smallEtaleBaseChange f).obj V).left ⟶ X := pullback.snd V.hom f
    have hz : (z.1 ≫ q) ≫ cX = 𝟙 _ := z.2
    have hp : p ≫ V.hom = q ≫ f := pullback.condition
    change ((z.1 ≫ p) ≫ V.hom) ≫ cY = 𝟙 _
    calc
      _ = (z.1 ≫ (p ≫ V.hom)) ≫ cY :=
        congrArg (fun k ↦ k ≫ cY) (Category.assoc z.1 p V.hom)
      _ = (z.1 ≫ (q ≫ f)) ≫ cY :=
        congrArg (fun k ↦ (z.1 ≫ k) ≫ cY) hp
      _ = (z.1 ≫ q) ≫ (f ≫ cY) :=
        (congrArg (fun k ↦ k ≫ cY) (Category.assoc z.1 q f).symm).trans
          (Category.assoc (z.1 ≫ q) f cY)
      _ = (z.1 ≫ q) ≫ cX := congrArg (fun k ↦ (z.1 ≫ q) ≫ k) hf
      _ = _ := hz⟩

include hf in

/-- A point of the fibre of `f`, as a rational point of the base change. -/
def chartDivisorPointLift (V : Y.Etale) (y : (etalePt (kPts cY)).obj V)
    (t : FibPt f (y.1 ≫ V.hom)) : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) :=
  ⟨fibLift f _ y.1 rfl t, by
    change (fibLift f _ y.1 rfl t ≫ pullback.snd V.hom f) ≫ cX = 𝟙 _
    rw [fibLift_snd, ← hf, ← Category.assoc, t.property]
    exact y.2⟩

include hf in
theorem chartDivisorPointLift_map (V : Y.Etale) (y : (etalePt (kPts cY)).obj V)
    (t : FibPt f (y.1 ≫ V.hom)) :
    chartDivisorPointMap f cX cY hf V (chartDivisorPointLift f cX cY hf V y t) = y :=
  Subtype.ext (fibLift_fst f (y.1 ≫ V.hom) y.1 rfl t)

end WeilConjectures.PoincareDuality.TraceFK


