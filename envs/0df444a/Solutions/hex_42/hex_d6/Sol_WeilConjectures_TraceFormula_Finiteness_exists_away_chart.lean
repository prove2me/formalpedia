-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:41:44.343429+00:00
-- url     : https://prove2.me/submissions/5b7bd3ed-4e04-4f14-b097-e8921200653e

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
import Theorems.hex_86.hex_fb.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_span_principal
import Theorems.hex_a6.hex_28.Thm_WeilConjectures_ProjLine_chartiota_bcMap
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ULift.algebra' in

/-- The divisor is principal on a chart after inverting one element -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] (i j : Fin 2) (hij : i ≠ j) :
    ∃ (a : A) (_ : a ≠ 0) (g : A[X]), ∀ (B : Type) [CommRing B] [Algebra A B],
      IsUnit (algebraMap A B a) →
      (chartι (ULift.{0} ℤ) B i j hij) ⁻¹' Set.range (jB i0 B) =
        {x | g.map (algebraMap A B) ∉ x.asIdeal} := by
  let c := chartι (ULift.{0} ℤ) A i j hij
  let Zc : Set (PrimeSpectrum A[X]) := c ⁻¹' Set.range i0
  have hZc : IsClosed Zc := i0.isClosedEmbedding.isClosed_range.preimage c.continuous
  obtain ⟨a, ha, g, hgJ, hJ⟩ := exists_away_span_principal A (PrimeSpectrum.vanishingIdeal Zc)
  refine ⟨a, ha, g, fun B _ _ hu ↦ ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    WeilConjectures.ProjLine.chartiota_bcMap, Scheme.Hom.comp_apply, Scheme.Opens.range_ι]
  change c ((Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap A B)))) x) ∉
    Set.range i0 ↔ _
  set y := (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap A B)))) x
  have hy : y.asIdeal = x.asIdeal.comap (Polynomial.mapRingHom (algebraMap A B)) := rfl
  have hZ : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Zc : Set A[X]) = Zc :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Zc).trans hZc.closure_eq
  have hmem : ∀ z : PrimeSpectrum A[X], z ∈ Zc ↔ PrimeSpectrum.vanishingIdeal Zc ≤ z.asIdeal :=
    fun z ↦ (Set.ext_iff.mp hZ z).symm.trans
      ((PrimeSpectrum.mem_zeroLocus _ _).trans SetLike.coe_subset_coe)
  change ¬ ((y : PrimeSpectrum A[X]) ∈ Zc) ↔ _
  refine (not_congr (hmem y)).trans (not_congr ?_)
  constructor
  · intro h
    have := h hgJ
    rwa [hy, Ideal.mem_comap] at this
  · intro h j hj
    have hCa : Polynomial.C a ∉ y.asIdeal := by
      rw [hy, Ideal.mem_comap, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact fun h' ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h'
        (Polynomial.isUnit_C.mpr hu))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hJ j hj)
    have hgy : g ∈ y.asIdeal := by rwa [hy, Ideal.mem_comap]
    have : Polynomial.C a * j ∈ y.asIdeal := hq ▸ Ideal.mul_mem_left _ _ hgy
    exact (y.isPrime.mem_or_mem this).resolve_left hCa

section Q

variable {A : Type}
  [CommRing A]
  {D0 : Scheme.{0}}
  (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0]
  (i j : Fin 2)
  (hij : i ≠ j)
  (B : Type)
  [CommRing B]
  [Algebra A B]

end Q

section BC

variable {A : Type}
  [CommRing A]
  {D0 : Scheme.{0}}
  (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0]
  (i j : Fin 2)
  (hij : i ≠ j)
  (B0 : Type)
  [CommRing B0]
  [Algebra A B0]

variable (B' : Type)
  [CommRing B']

end BC

section ChartXB

variable {D0 : Scheme.{0}}

end ChartXB

section C0Facts

variable {D0 : Scheme.{0}}

end C0Facts

end WeilConjectures.TraceFormula.Finiteness
end

end
