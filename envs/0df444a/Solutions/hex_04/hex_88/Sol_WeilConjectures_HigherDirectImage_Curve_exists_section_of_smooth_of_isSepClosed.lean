-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:50.372518+00:00
-- url     : https://prove2.me/submissions/1698e48c-04ea-45cc-b4ff-7aced3a5382c

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Definitions.hex_38.hex_5d.Def_WeilConjectures_HigherDirectImage_CurveSepPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.HigherDirectImage.Curve

variable {κ : Type} [Field κ] [IsSepClosed κ]

/-- A nonempty smooth scheme over a separably closed field has a rational point -/
theorem _root_.solution {X : Scheme.{0}} (c : X ⟶ Spec (.of κ))
    [Smooth c] [Nonempty X] :
    ∃ σ : Spec (.of κ) ⟶ X, σ ≫ c = 𝟙 _ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  set g : Spec Γ(X, U) ⟶ Spec (.of κ) := hU.isoSpec.inv ≫ U.ι ≫ c
  set φ := Spec.preimage g
  have hg : Spec.map φ = g := Spec.map_preimage g
  have hsm : φ.hom.Smooth := by
    rw [← HasRingHomProperty.Spec_iff (P := @Smooth), hg]
    infer_instance
  algebraize [φ.hom]
  have : Nontrivial Γ(X, U) := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨hU.isoSpec.hom ⟨x, hxU⟩⟩
  obtain ⟨ψ⟩ := exists_algHom_of_smooth (κ := κ) Γ(X, U)
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hU.isoSpec.inv ≫ U.ι, ?_⟩
  have : φ ≫ CommRingCat.ofHom ψ.toRingHom = 𝟙 _ := by
    ext y
    exact ψ.commutes y
  calc _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ g := by simp [g]
    _ = _ := by rw [← hg, ← Spec.map_comp, this, Spec.map_id]

end WeilConjectures.HigherDirectImage.Curve
end

end
