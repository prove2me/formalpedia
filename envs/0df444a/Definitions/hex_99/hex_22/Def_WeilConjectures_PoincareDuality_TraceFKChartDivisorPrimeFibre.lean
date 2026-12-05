-- Prove2me | Definitions.hex_99.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPrimeFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorPrimeFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:50.401894+00:00
-- url     : https://prove2.me/theorems/992235c5-40ed-5c43-833f-68afc312a35f
-- title:
--   Primes above a point of a chart
-- statement:
--   Points of a chart of $X$ above $y$ correspond to primes of the ring of the chart above the prime of $y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_7d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPointOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Primes above a point of a chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY]
  (dX : ChartData X) (dY : ChartData Y)
  (a : Spec dX.B ⟶ Spec dY.B)

omit [IsAlgClosed k] [IsIntegral X] [IsIntegral Y] in
set_option backward.isDefEq.respectTransparency.types false in
theorem chartPtIdeal_comp_over (l : Spec (.of k) ⟶ Spec dX.B) :
    dY.ptIdeal (l ≫ a) = (dX.ptIdeal l).comap (Spec.preimage a).hom := by
  have h : Spec.preimage (l ≫ a) = Spec.preimage a ≫ Spec.preimage l := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  unfold ChartData.ptIdeal
  rw [h, CommRingCat.hom_comp, RingHom.comap_ker]

set_option backward.isDefEq.respectTransparency.types false in

/-- Points above `y` correspond to primes above the prime of `y`. -/
def chartDivisorPrimeFibreEquiv
    (ha : a ≫ dY.obj.hom ≫ cY = dX.obj.hom ≫ cX)
    (y : (etalePt (kPts cY)).obj dY.obj) :
    letI : Algebra dY.B dX.B := (Spec.preimage a).hom.toAlgebra
    {l : (etalePt (kPts cX)).obj dX.obj // l.1 ≫ a = y.1} ≃
      {q : HeightOneSpectrum dX.B // q.asIdeal.LiesOver (dY.hos y).asIdeal} := by
  letI : Algebra dY.B dX.B := (Spec.preimage a).hom.toAlgebra
  refine (chartPointHeightOneEquiv cX dX).subtypeEquiv fun l ↦ ?_
  change l.1 ≫ a = y.1 ↔ (dX.ptIdeal l.1).LiesOver (dY.ptIdeal y.1)
  rw [Ideal.liesOver_iff]
  change l.1 ≫ a = y.1 ↔ dY.ptIdeal y.1 = (dX.ptIdeal l.1).comap (Spec.preimage a).hom
  rw [← chartPtIdeal_comp_over dX dY a]
  constructor
  · exact fun h ↦ congrArg dY.ptIdeal h.symm
  · intro h
    let t : (etalePt (kPts cY)).obj dY.obj := ⟨l.1 ≫ a, by
      change ((l.1 ≫ a) ≫ dY.obj.hom) ≫ cY = 𝟙 _
      calc
        _ = l.1 ≫ (a ≫ dY.obj.hom ≫ cY) :=
          (Category.assoc _ _ _).trans (Category.assoc _ _ _)
        _ = l.1 ≫ (dX.obj.hom ≫ cX) :=
          congrArg (fun b : Spec dX.B ⟶ Spec (.of k) ↦ l.1 ≫ b) ha
        _ = 𝟙 _ := (Category.assoc _ _ _).symm.trans l.2⟩
    exact congrArg Subtype.val (dY.ptIdeal_injective (l₁ := t) (l₂ := y) h.symm)

end WeilConjectures.PoincareDuality.TraceFK


