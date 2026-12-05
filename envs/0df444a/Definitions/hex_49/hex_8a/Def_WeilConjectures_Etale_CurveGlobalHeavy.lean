-- Prove2me | Definitions.hex_49.hex_8a.Def_WeilConjectures_Etale_CurveGlobalHeavy
-- name    : WeilConjectures_Etale_CurveGlobalHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:40.206907+00:00
-- url     : https://prove2.me/theorems/498a51d2-107c-5ea8-827b-a1ad54713868
-- title:
--   The divisor of a global rational function read on the identity chart
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - On any chart datum $d$ with a morphism to the final object, the image of `globalUnit X f` is $f$ viewed in the fraction field of the chart (`ψ_globalUnit`).
--   - For $k$ separably closed and a $k$-point $x$ in the nonempty affine open $U$, the value at $x$ of the divisor map applied to `globalUnit X f` is the order at the prime of $x$ of $f$, computed in the identity chart of $U$ (`divMap_globalUnit`).
--
--   This heavy companion holds these two computations, which the bundle on the identity chart leaves aside.
-- source:
--   Auxiliary lemmas of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_30.hex_e5.Thm_WeilConjectures_Etale_ChartData_psi_snd
import Definitions.hex_c2.hex_d0.Def_WeilConjectures_Etale_CurveGlobal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor of a global rational function read on the identity chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] ChartData.alg Curve.rightAlg

omit [SmoothOfRelativeDimension 1 c] in

lemma ψ_globalUnit (d : ChartData X) (j : d.obj ⟶ termObj X) (f : X.functionFieldˣ) :
    d.ψ (Gm.unit _ ((Gpush X).obj.map j.op (globalUnit X f))).1 =
      algebraMap X.functionField d.L f := by
  have e1 := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso X.functionField).inv f))
    (Scheme.Hom.comp_appTop ((smallEtaleBaseChange (genericMap X)).map j).left
      (pullback.snd (termObj X).hom (genericMap X)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
  change d.ψ (((smallEtaleBaseChange (genericMap X)).map j).left.appTop
    ((pullback.snd (termObj X).hom (genericMap X)).appTop
      ((Scheme.ΓSpecIso X.functionField).inv f))) = _
  erw [← e1]
  rw [baseChange_map_snd]
  exact (WeilConjectures.Etale.ChartData.psi_snd d) f

variable [IsSepClosed k]

lemma divMap_globalUnit (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U)
    (f : X.functionFieldˣ) :
    Cech.val ((divMap c).hom.app (op (termObj X)) (globalUnit X f)) x =
      (idChart c hU).ordAt (curveLiftPt c x hU hx).1
        (algebraMap X.functionField (idChart c hU).L f) := by
  conv_lhs => rw [← map_curveLiftPt c x hU hx, divMap_val]
  have := congrArg (fun φ ↦ φ (curveLiftPt c x hU hx))
    (divMapP_naturality c (idChartMap c hU) (globalUnit X f))
  simp only [Function.comp_apply] at this
  rw [← this, divMapP_app]
  change (idChart c hU).ordAt (curveLiftPt c x hU hx).1 ((idChart c hU).ψ
    (Gm.unit _ ((Gpush X).obj.map (idChartMap c hU).op (globalUnit X f))).1) = _
  rw [ψ_globalUnit]

end WeilConjectures.Etale


