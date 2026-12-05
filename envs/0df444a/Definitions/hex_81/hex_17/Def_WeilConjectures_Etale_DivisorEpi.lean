-- Prove2me | Definitions.hex_81.hex_17.Def_WeilConjectures_Etale_DivisorEpi
-- name    : WeilConjectures_Etale_DivisorEpi
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:53.427439+00:00
-- url     : https://prove2.me/theorems/8117565e-0997-5ef1-ad7c-b6651c150e11
-- title:
--   Localizing a chart of a curve away from an element
-- statement:
--   Let $X$ be an integral scheme (universe $0$). A chart datum $d$ (`ChartData X`) is a nonempty affine open $U\subseteq X$ with an étale ring map $\varphi:\Gamma(X,U)\to B$, $B$ a Dedekind domain. For $s\in B$, $s\ne 0$:
--   - `d.away hs` is the chart datum with the same open $U$ and ring $B[1/s]$ (étale over $\Gamma(X,U)$, still a Dedekind domain);
--   - `d.awayMap hs` is the morphism of étale $X$-schemes $\operatorname{Spec}B[1/s]\to\operatorname{Spec}B$, whose ring map is $B\to B[1/s]$ (`ringMap_awayMap`);
--   - for $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$ with $k$ separably closed, $s$ does not lie in the prime of any $k$-point of the localized chart (`away_point_not_mem`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_5f.Def_WeilConjectures_Curve_LocalPrincipal
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Localizing a chart of a curve away from an element -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X]

namespace ChartData

variable (d : ChartData X) {s : d.B} (hs : s ≠ 0)

/-- The chart datum obtained by inverting a nonzero element `s` of the chart ring. -/
def away : ChartData X where
  U := d.U
  hU := d.hU
  ne := d.ne
  B := CommRingCat.of (Localization.Away s)
  φ := d.φ ≫ CommRingCat.ofHom (algebraMap d.B (Localization.Away s))
  hφ := RingHom.Etale.stableUnderComposition _ _ d.hφ
    (RingHom.etale_algebraMap.mpr inferInstance)
  dom := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  ded :=
    have : IsDomain (Localization.Away s) := IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
    IsLocalization.isDedekindDomain d.B (powers_le_nonZeroDivisors_of_noZeroDivisors hs) _

/-- The morphism from the localized chart `Spec B[1/s]` to the chart `Spec B`. -/
def awayMap : (d.away hs).obj ⟶ d.obj :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap d.B (Localization.Away s))))
    (by
      change Spec.map _ ≫ Spec.map d.φ ≫ d.hU.fromSpec = Spec.map (d.φ ≫ _) ≫ d.hU.fromSpec
      rw [Spec.map_comp, Category.assoc]) trivial

lemma ringMap_awayMap :
    ringMap (d.awayMap hs) = CommRingCat.ofHom (algebraMap d.B (Localization.Away s)) :=
  Spec.preimage_map _

end ChartData

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] ChartData.alg Curve.rightAlg

lemma away_point_not_mem (d : ChartData X) {s : d.B} (hs : s ≠ 0)
    (l' : (etalePt (kPts c)).obj (d.away hs).obj) :
    s ∉ d.ptIdeal ((etalePt (kPts c)).map (d.awayMap hs) l').1 := by
  change s ∉ d.ptIdeal (l'.1 ≫ (d.awayMap hs).left)
  erw [ptIdeal_comp]
  rw [ChartData.ringMap_awayMap, Ideal.mem_comap]
  intro h
  exact (inferInstance : ((d.away hs).ptIdeal l'.1).IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s))

end WeilConjectures.Etale


