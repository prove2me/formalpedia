-- Prove2me | solution 1 for WeilConjectures.P1Proper.etale_of_forall_etale_pullback_truncSpec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:25:04.797194+00:00
-- url     : https://prove2.me/submissions/188b9ff4-a443-4c9b-a3c0-784512a52d32

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
import Theorems.hex_1d.hex_67.Thm_WeilConjectures_P1Proper_exists_affine_etale_of_mem_range

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.etale_of_forall_etale_pullback_truncSpec`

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

variable {X Y S T : Scheme.{u}}
  {f : T ⟶ S}
  {g : Y ⟶ X}

end Sections

section Local

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

end Local

section Global

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

/-- Étaleness of a finite morphism from étaleness on all thickenings -/
theorem _root_.solution (hI : I ≤ Ideal.jacobson ⊥)
    (hG : ∀ n : ℕ, Etale (pullback.snd G (pullback.fst f (truncSpec R I n)))) :
    Etale G := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    etale_stableUnderCompositionWithLocalizationAwaySource]
  set E : Set U := {u | ∃ (V : X.affineOpens) (W : U.affineOpens) (_ : u ∈ W.1)
    (e : W.1 ≤ G ⁻¹ᵁ V.1), (G.appLE V W e).hom.Etale}
  have hEo : IsOpen E := by
    refine isOpen_iff_forall_mem_open.mpr fun u hu => ?_
    obtain ⟨V, W, hu, e, h⟩ := hu
    exact ⟨W.1, fun u' hu' => ⟨V, W, hu', e, h⟩, W.1.2, hu⟩
  have hE0 : ∀ w, pullback.fst G (pullback.fst f (truncSpec R I 0)) w ∈ E := fun w =>
    exists_affine_etale_of_mem_range I f G hG w
  suffices h : ∀ z, z ∈ E from h
  intro z
  by_contra hz
  have hcl : IsClosed ((G ≫ f) '' Eᶜ) := (G ≫ f).isClosedMap _ hEo.isClosed_compl
  obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal ((G ≫ f) z).asIdeal
    ((G ≫ f) z).isPrime.ne_top
  let m : PrimeSpectrum R := ⟨M, hM.isPrime⟩
  have hm : m ∈ (G ≫ f) '' Eᶜ := by
    have hzE : (G ≫ f) z ∈ (G ≫ f) '' Eᶜ := ⟨z, hz, rfl⟩
    refine hcl.closure_subset (closure_mono (Set.singleton_subset_iff.mpr hzE) ?_)
    exact (PrimeSpectrum.le_iff_mem_closure _ m).mp hzM
  obtain ⟨z', hz', hz'm⟩ := hm
  have hIM : I ≤ M := hI.trans ((Ideal.jacobson_mono bot_le).trans
    (Ideal.jacobson_eq_self_of_isMaximal (I := M)).le)
  have hmr : m ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ I ^ (0 + 1)))) := by
    rw [show algebraMap R (R ⧸ I ^ (0 + 1)) = Ideal.Quotient.mk _ from rfl,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    rw [PrimeSpectrum.mem_zeroLocus, Ideal.mk_ker, zero_add, pow_one]
    exact hIM
  obtain ⟨m₀, hm₀⟩ := hmr
  obtain ⟨y, hy1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := truncSpec R I 0) (G z') m₀ (by
      rw [← Scheme.Hom.comp_apply, hz'm]
      exact hm₀.symm)
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := G)
    (g := pullback.fst f (truncSpec R I 0)) z' y hy1.symm
  exact hz' (hw1 ▸ hE0 w)

end Global

end WeilConjectures.P1Proper
end

end
