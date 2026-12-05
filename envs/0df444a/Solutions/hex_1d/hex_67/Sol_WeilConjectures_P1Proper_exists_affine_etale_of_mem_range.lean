-- Prove2me | solution 1 for WeilConjectures.P1Proper.exists_affine_etale_of_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:32.994982+00:00
-- url     : https://prove2.me/submissions/2a09f674-e82d-4b65-904a-917a1ca41b5e

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
import Theorems.hex_be.hex_85.Thm_WeilConjectures_P1Proper_exists_etale_away_of_isPushout_system

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.exists_affine_etale_of_mem_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Sections

variable {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  (H : IsPullback g iY iX f)
  {US : S.Opens} {UT : T.Opens} {UX : X.Opens} (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US)
  {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)

end Sections

section Local

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

/-- Affine charts for the étaleness of a finite morphism over thickenings -/
theorem _root_.solution
    (hG : ∀ n : ℕ, Etale (pullback.snd G (pullback.fst f (truncSpec R I n))))
    (w : ↥(pullback G (pullback.fst f (truncSpec R I 0)))) :
    ∃ (V : X.affineOpens) (W : U.affineOpens)
      (_ : pullback.fst G (pullback.fst f (truncSpec R I 0)) w ∈ W.1) (e : W.1 ≤ G ⁻¹ᵁ V.1),
      (G.appLE V W e).hom.Etale := by
  set u := pullback.fst G (pullback.fst f (truncSpec R I 0)) w with hu_def
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hV, hxV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (G u))
  set W : U.Opens := G ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage G
  have hu : u ∈ W := hxV

  let pn : ∀ n, pullback f (truncSpec R I n) ⟶ X := fun n => pullback.fst f (truncSpec R I n)
  let qn : ∀ n, pullback f (truncSpec R I n) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) :=
    fun n => pullback.snd f (truncSpec R I n)
  let Vn : ∀ n, (pullback f (truncSpec R I n)).Opens := fun n => pn n ⁻¹ᵁ V ⊓ qn n ⁻¹ᵁ ⊤
  let fn : ∀ n, pullback G (pn n) ⟶ U := fun n => pullback.fst G (pn n)
  let gn : ∀ n, pullback G (pn n) ⟶ pullback f (truncSpec R I n) := fun n => pullback.snd G (pn n)
  let Wn : ∀ n, (pullback G (pn n)).Opens := fun n => fn n ⁻¹ᵁ W ⊓ gn n ⁻¹ᵁ Vn n
  have hVn : ∀ n, IsAffineOpen (Vn n) := fun n =>
    isAffineOpen_of_isPullback (IsPullback.of_hasPullback f (truncSpec R I n)) (US := ⊤)
      (UT := ⊤) (UX := V) le_top le_top rfl (isAffineOpen_top _) (isAffineOpen_top _) hV
  have hWn : ∀ n, IsAffineOpen (Wn n) := fun n =>
    isAffineOpen_of_isPullback (IsPullback.of_hasPullback G (pn n)) (US := V) (UT := Vn n)
      (UX := W) inf_le_left le_rfl rfl hV (hVn n) hW
  have hB : ∀ n, IsPushout (f.appLE ⊤ V le_top) ((truncSpec R I n).appLE ⊤ ⊤ le_top)
      ((pn n).appLE V (Vn n) inf_le_left) ((qn n).appLE ⊤ (Vn n) inf_le_right) := fun n =>
    isPushout_appLE_of_isPullback (IsPullback.of_hasPullback f (truncSpec R I n)) le_top le_top
      rfl (isAffineOpen_top _) (isAffineOpen_top _) hV
  have hC : ∀ n, IsPushout (G.appLE V W le_rfl) ((pn n).appLE V (Vn n) inf_le_left)
      ((fn n).appLE W (Wn n) inf_le_left) ((gn n).appLE (Vn n) (Wn n) inf_le_right) := fun n =>
    isPushout_appLE_of_isPullback (IsPullback.of_hasPullback G (pn n)) inf_le_left le_rfl rfl
      hV (hVn n) hW
  have het : ∀ n, ((gn n).appLE (Vn n) (Wn n) inf_le_right).hom.Etale := fun n =>
    HasRingHomProperty.appLE @Etale (gn n) (hG n) ⟨Vn n, hVn n⟩ ⟨Wn n, hWn n⟩ inf_le_right
  have hnoeth : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hφ : (G.appLE V W le_rfl).hom.FiniteType := by
    have := IsFinite.finite_app G V hV
    rw [Scheme.Hom.app_eq_appLE] at this
    exact this.finiteType

  have hw : w ∈ Wn 0 := by
    refine ⟨hu, ?_, trivial⟩
    change pn 0 (gn 0 w) ∈ V
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact hu
  set q := hW.primeIdealOf ⟨u, hu⟩
  have hq : RingHom.ker ((fn 0).appLE W (Wn 0) inf_le_left).hom ≤ q.asIdeal := by
    intro x hx
    have key := IsAffineOpen.comap_primeIdealOf_appLE W hW (Wn 0) (hWn 0) inf_le_left hw
    rw [show q = hW.primeIdealOf ⟨fn 0 w, hu⟩ from rfl, ← key, PrimeSpectrum.comap_asIdeal,
      Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  obtain ⟨s, hs, hE⟩ := exists_etale_away_of_isPushout_system (f.appLE ⊤ V le_top)
    (G.appLE V W le_rfl) hφ (gammaIdeal I) _ (fun n => (truncSpec R I n).appLE ⊤ ⊤ le_top)
    (fun n => (appLE_truncSpec_surjective_ker I n).1)
    (fun n => (appLE_truncSpec_surjective_ker I n).2) _ _ _ hB _ _ _ hC het q.asIdeal hq

  have hus : u ∈ U.basicOpen s := by
    have : hW.primeIdealOf ⟨u, hu⟩ ∈ hW.fromSpec ⁻¹ᵁ U.basicOpen s := by
      rw [hW.fromSpec_preimage_basicOpen]; exact hs
    change hW.fromSpec (hW.primeIdealOf ⟨u, hu⟩) ∈ U.basicOpen s at this
    rwa [hW.fromSpec_primeIdealOf] at this
  refine ⟨⟨V, hV⟩, ⟨U.basicOpen s, hW.basicOpen s⟩, hus, (U.basicOpen_le s).trans le_rfl, ?_⟩
  rw [← G.appLE_map le_rfl (homOfLE (U.basicOpen_le s)).op, CommRingCat.hom_comp]
  let := (U.presheaf.map (homOfLE (U.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(U, U.basicOpen s) := hW.isLocalization_basicOpen s
  let e := IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) Γ(U, U.basicOpen s)
  have he : (U.presheaf.map (homOfLE (U.basicOpen_le s)).op).hom =
      e.toRingHom.comp (algebraMap Γ(U, W) (Localization.Away s)) := by
    ext x
    exact (e.commutes x).symm
  rw [he, RingHom.comp_assoc]
  exact RingHom.Etale.respectsIso.1 _ _ hE

end Local

section Global

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

end Global

end WeilConjectures.P1Proper
end

end
