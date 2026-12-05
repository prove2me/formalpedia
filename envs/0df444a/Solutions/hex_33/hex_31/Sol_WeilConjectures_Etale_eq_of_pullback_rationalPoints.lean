-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_pullback_rationalPoints
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:35:57.210381+00:00
-- url     : https://prove2.me/submissions/c87f55d3-2c4a-4904-93d5-2ac5ac805d64

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Theorems.hex_b6.hex_79.Thm_WeilConjectures_Etale_isIso_iff_closed_fiber_geometric_stalks
import Theorems.hex_18.hex_df.Thm_AlgebraicGeometry_eq_specMap_comp_pointOfClosedPoint_of_apply_closedPoint_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_pullback_rationalPoints`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale.BC8

private theorem isClosed_of_isClosed_asFiber {K : Type} [Field K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) (z : S) (hz : IsClosed ({π.asFiber z} : Set (π.fiber (π z)))) :
    IsClosed ({z} : Set S) := by
  have hpre : IsClosed (π ⁻¹' {π z}) := by
    have : ({π z} : Set (Spec (.of K))) = Set.univ :=
      Set.eq_univ_of_forall (fun y => Subsingleton.elim y (π z))
    rw [this, Set.preimage_univ]
    exact isClosed_univ
  have h1 := (π.fiberHomeo (π z)).isClosedMap _ hz
  rw [Set.image_singleton] at h1
  have h2 := hpre.isClosedMap_subtype_val _ h1
  rw [Set.image_singleton, Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberι_asFiber] at h2
  exact h2

end WeilConjectures.Etale.BC8

namespace WeilConjectures.Etale

open BC8

/-- Maps of étale sheaves are determined by their pullbacks to rational points -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] {F G : SmallEtaleAbelianSheaf S} (f g : F ⟶ G)
    (h : ∀ x : Spec (.of K) ⟶ S, x ≫ π = 𝟙 _ →
      (smallEtalePullback x).map f = (smallEtalePullback x).map g) :
    f = g := by
  suffices hι : IsIso (coequalizer.π f g) by
    rw [← cancel_mono (coequalizer.π f g)]
    exact coequalizer.condition f g
  rw [isIso_iff_closed_fiber_geometric_stalks π]
  intro Ω _ _ s hs
  have hpt : s default = s (IsLocalRing.closedPoint Ω) := congrArg s (Subsingleton.elim _ _)
  have hz : IsClosed ({s (IsLocalRing.closedPoint Ω)} : Set S) := by
    rw [← hpt]
    exact isClosed_of_isClosed_asFiber π _ hs
  have hsp : s ≫ π = Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ π)).hom) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have ht := eq_specMap_comp_pointOfClosedPoint_of_apply_closedPoint_eq _ π s hsp _ hz rfl
  set t := Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ π)).hom)
  set x := pointOfClosedPoint π (s (IsLocalRing.closedPoint Ω)) hz
  have hxπ : x ≫ π = 𝟙 _ := pointOfClosedPoint_comp π _ hz
  have hfg : (Scheme.pointSmallEtale s).sheafFiber.map f =
      (Scheme.pointSmallEtale s).sheafFiber.map g := by
    rw [ht]
    rw [← NatIso.naturality_2 (sheafFiberPullbackIso x t) f,
      ← NatIso.naturality_2 (sheafFiberPullbackIso x t) g]
    simp only [Functor.comp_map]
    rw [h x hxπ]
  have hp : PreservesFiniteColimits ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})) :=
    inferInstance
  rw [← ι_comp_coequalizerComparison f g (Scheme.pointSmallEtale s).sheafFiber]
  have := coequalizer.π_of_eq hfg
  infer_instance

end WeilConjectures.Etale
end

end
