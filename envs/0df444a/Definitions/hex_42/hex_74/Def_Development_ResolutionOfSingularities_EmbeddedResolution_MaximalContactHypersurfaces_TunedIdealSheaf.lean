-- Prove2me | Definitions.hex_42.hex_74.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdealSheaf
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdealSheaf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:21.730677+00:00
-- url     : https://prove2.me/theorems/4274aa28-8e00-538f-8330-fa0a5f7f14ad
-- title:
--   Tuned Ideal Sheaf
-- statement:
--   Definitions and structural lemmas for Tuned Ideal Sheaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/MaximalContactHypersurfaces/TunedIdealSheaf.lean

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_c0.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdeal
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_3b.hex_79.Thm_FunctorialResolution_EmbeddedResolution_tunedIdeal_le_iff
import Theorems.hex_df.hex_79.Thm_FunctorialResolution_EmbeddedResolution_tuningMonomial_eq_prod
import Theorems.hex_43.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_tuningMonomial_le_tunedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal


set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory
namespace FunctorialResolution.EmbeddedResolution
theorem ideal_map_prod_range {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)
theorem map_tuningMonomial_of_map_derivIdealIterate (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (derivIdealIterate k j J) = derivIdealIterate k j (Ideal.map φ J)) :
    Ideal.map φ (tuningMonomial k J m c) = tuningMonomial k (Ideal.map φ J) m c := by
  rw [tuningMonomial_eq_prod, tuningMonomial_eq_prod, ideal_map_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]
theorem map_tunedIdeal_of_map_derivIdealIterate (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (derivIdealIterate k j J) = derivIdealIterate k j (Ideal.map φ J)) :
    Ideal.map φ (tunedIdeal k J m s) = tunedIdeal k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (tunedIdeal_le_iff k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, map_tuningMonomial_of_map_derivIdealIterate k φ J m c h]
    exact tuningMonomial_le_tunedIdeal k (Ideal.map φ J) m s c hc
  · refine (tunedIdeal_le_iff k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← map_tuningMonomial_of_map_derivIdealIterate k φ J m c h]
    exact Ideal.map_mono (tuningMonomial_le_tunedIdeal k J m s c hc)
theorem map_tunedIdeal_basicOpen (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@tunedIdeal k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m s) =
        @tunedIdeal k _ _ _ (sectionsAlgebra k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let algU : Algebra k Γ(X, U.1) := sectionsAlgebra k p U.1
  let algV : Algebra k Γ(X, X.basicOpen f) := sectionsAlgebra k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@derivIdealIterate k _ Γ(X, U.1) _ algU j (I.ideal U)) =
        @derivIdealIterate k _ Γ(X, X.basicOpen f) _ algV j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (derivIdealSheafIterate k p j I).map_ideal_basicOpen U f
    rw [derivIdealSheafIterate_ideal, derivIdealSheafIterate_ideal] at h1
    exact h1.trans (congrArg (@derivIdealIterate k _ Γ(X, X.basicOpen f) _ algV j) hI.symm)
  have h2 := @map_tunedIdeal_of_map_derivIdealIterate k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ algU algV
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @tunedIdeal k _ Γ(X, X.basicOpen f) _ algV J m s) hI)
noncomputable def tunedIdealSheafOfSections (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @tunedIdeal k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := map_tunedIdeal_basicOpen k p I m s
end FunctorialResolution.EmbeddedResolution


