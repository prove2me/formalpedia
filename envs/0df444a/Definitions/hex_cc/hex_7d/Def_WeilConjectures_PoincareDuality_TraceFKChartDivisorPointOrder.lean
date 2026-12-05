-- Prove2me | Definitions.hex_cc.hex_7d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPointOrder
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorPointOrder
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:11.427158+00:00
-- url     : https://prove2.me/theorems/cc7d07f0-7184-52b0-aaeb-f10458387558
-- title:
--   Points of a chart and height-one primes
-- statement:
--   `chartPointHeightOneEquiv`: the $k$-points of an affine integral chart of a curve are its height-one primes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_02.hex_d2.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFraction
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points of a chart and height-one primes -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite IsDedekindDomain
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k]
  {X : Scheme.{0}} [IsIntegral X] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (d : ChartData X)

attribute [local instance] ChartData.alg Curve.rightAlg

set_option backward.isDefEq.respectTransparency.types false in
omit [IsAlgClosed k] [IsIntegral X] in
private theorem chartPtIdeal_eq_closedPoint (l : Spec (.of k) ⟶ Spec d.B) :
    d.ptIdeal l = (l (IsLocalRing.closedPoint k)).asIdeal := by
  change RingHom.ker (Spec.preimage l).hom = _
  conv_rhs => rw [← Spec.map_preimage l]
  rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal,
    show (IsLocalRing.closedPoint k).asIdeal = ⊥ from Ideal.eq_bot_of_prime _,
    RingHom.ker_eq_comap_bot]

set_option backward.isDefEq.respectTransparency.types false in

/-- The `k`-points of an affine chart are its height-one primes. -/
def chartPointHeightOneEquiv :
    (etalePt (kPts c)).obj d.obj ≃ HeightOneSpectrum d.B := by
  refine Equiv.ofBijective (d.hos (c := c)) ⟨d.hos_injective, ?_⟩
  intro q
  let α : Spec d.B ⟶ Spec (.of k) := d.obj.hom ≫ c
  have : Etale d.obj.hom := d.obj.prop
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : LocallyOfFiniteType α := inferInstanceAs (LocallyOfFiniteType (d.obj.hom ≫ c))
  let z : Spec d.B := ⟨q.asIdeal, q.isPrime⟩
  have hz : IsClosed ({z} : Set (Spec d.B)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mpr q.isMaximal
  let l : Spec (.of k) ⟶ Spec d.B := pointOfClosedPoint α z hz
  let w : (etalePt (kPts c)).obj d.obj := ⟨l, by
    change (l ≫ d.obj.hom) ≫ c = 𝟙 _
    rw [Category.assoc]
    exact pointOfClosedPoint_comp α z hz⟩
  refine ⟨w, HeightOneSpectrum.ext ?_⟩
  change d.ptIdeal l = q.asIdeal
  have hl : l (IsLocalRing.closedPoint k) = z :=
    pointOfClosedPoint_apply α z hz (IsLocalRing.closedPoint k)
  exact (chartPtIdeal_eq_closedPoint d l).trans
    (congrArg (fun x : PrimeSpectrum d.B ↦ x.asIdeal) hl)

end WeilConjectures.PoincareDuality.TraceFK


