-- Prove2me | Definitions.hex_a1.hex_c2.Def_WeilConjectures_Etale_P1VanishChart
-- name    : WeilConjectures_Etale_P1VanishChart
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:35.475648+00:00
-- url     : https://prove2.me/theorems/a1c285a1-e181-5f4b-bf3f-ce80fa0c52c9
-- title:
--   Henselizations of pairs as limits of étale charts
-- statement:
--   - `GabberHyp K`: for every $q$ and every torsion sheaf $F$ on $\operatorname{Spec}B^h$, $B^h$ the henselization of $(B,K)$, restriction $H^q(\operatorname{Spec}B^h,F)\to H^q(\operatorname{Spec}B^h/KB^h,F|)$ is surjective.
--   - For an étale $u:\operatorname{Spec}B\to X$: `chartSystem K u` is the cofiltered system of étale $X$-schemes underlying the henselization (affine, quasi-compact, quasi-separated, with affine transition maps; instances), `chartCone`, `isLimitChartCone` its limit $\operatorname{Spec}B^h$, `chartToBase` the map to $X$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_ad.Def_WeilConjectures_Etale_HenselizationPairLimit
import Definitions.hex_d7.hex_98.Def_WeilConjectures_Etale_P1VanishBasic
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselizations of pairs as limits of étale charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open Henselization

/-- Restriction to the reduction of the henselization of a pair is surjective on cohomology of torsion sheaves. -/
def GabberHyp {B : Type u} [CommRing B] (K : Ideal B) : Prop :=
  ∀ (q : ℕ) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of (pairHenselization K)))),
    HenselPair.IsTorsionSheaf F →
      Function.Surjective
        (GabberAffine.res (HenselPair.specMk (K.map (algebraMap B (pairHenselization K)))) F q)

section Henselization

variable {X : Scheme.{u}} {B : Type u} [CommRing B] (K : Ideal B)
  (u : Spec (CommRingCat.of B) ⟶ X) [Etale u]

/-- The cofiltered system of étale charts underlying the henselization of a pair. -/
abbrev chartSystem : PairIndex K ⥤ X.Etale := pairSystem K ⋙ etaleMap u

/-- Each chart is affine. Registered as an instance. -/
instance instIsAffineLeftSchemeDiscretePUnitObjPairIndexEtaleChartSystem (j : PairIndex K) : IsAffine ((chartSystem K u).obj j).left :=
  inferInstanceAs (IsAffine ((pairSystem K).obj j).left)

/-- Transition maps of charts are affine. Registered as an instance. -/
instance instIsAffineHomLeftSchemeDiscretePUnitMapPairIndexEtaleChartSystem {j k : PairIndex K} (a : j ⟶ k) : IsAffineHom ((chartSystem K u).map a).left :=
  inferInstanceAs (IsAffineHom ((pairSystem K).map a).left)

/-- Each chart is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitObjPairIndexEtaleChartSystem (j : PairIndex K) : CompactSpace ((chartSystem K u).obj j).left :=
  inferInstanceAs (CompactSpace ((pairSystem K).obj j).left)

/-- Each chart is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitObjPairIndexEtaleChartSystem (j : PairIndex K) : QuasiSeparatedSpace ((chartSystem K u).obj j).left :=
  inferInstanceAs (QuasiSeparatedSpace ((pairSystem K).obj j).left)

/-- The limit cone of the chart system, with vertex the spectrum of the henselization. -/
abbrev chartCone : Cone (ProLim.Ed (chartSystem K u)) := pairCone K

/-- The spectrum of the henselization is the limit of the chart system. -/
def isLimitChartCone : IsLimit (chartCone K u) := isLimitPairCone K

/-- The map from the spectrum of the henselization to `X`. -/
abbrev chartToBase : Spec (CommRingCat.of (pairHenselization K)) ⟶ X := pairToBase K ≫ u

lemma chartCone_π_comp (j : PairIndex K) :
    (chartCone K u).π.app j ≫ ((chartSystem K u).obj j).hom = chartToBase K u := by
  change (pairCone K).π.app j ≫ ((pairSystem K).obj j).hom ≫ u = pairToBase K ≫ u
  rw [← Category.assoc, pairCone_π_comp]

variable {K u}

end Henselization

lemma nsmul_id_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) {J : SmallEtaleAbelianSheaf X} {n : ℕ}
    (h : n • 𝟙 J = 0) : n • 𝟙 ((smallEtalePullback f).obj J) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

end WeilConjectures.Etale.P1Vanish


