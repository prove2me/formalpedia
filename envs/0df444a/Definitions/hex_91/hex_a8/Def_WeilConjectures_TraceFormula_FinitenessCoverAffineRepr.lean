-- Prove2me | Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
-- name    : WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:09.794842+00:00
-- url     : https://prove2.me/theorems/91a8208a-9eb4-599a-9eba-7e9ac8176c0b
-- title:
--   Locally framed sheaves
-- statement:
--   - `resid y`: the map from global sections to the residue field at $y$; an idempotent vanishing at all residue fields is zero (`idem_eq_zero`).
--   - `LocFramed L M₀`: every point of $X$ is in the image of an étale $W\to X$ over which $L$ has a frame with values in $M_0$.
--   - `frameSieve`: the sieve of étale objects over which $L$ has such a frame.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover
import Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally framed sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Idem

variable {Y : Scheme.{u}}

/-- Evaluation of global sections at the residue field of `y`. -/
def resid (y : Y) : Γ(Y, ⊤) →+* Y.residueField y :=
  (Y.presheaf.germ ⊤ y trivial ≫ Y.residue y).hom

lemma idem_eq_zero {e : Γ(Y, ⊤)} (he : IsIdempotentElem e) (h : ∀ y, resid y e = 0) : e = 0 := by
  apply TopCat.Presheaf.section_ext Y.sheaf ⊤ e 0
  intro y _
  rw [map_zero]
  set g := Y.presheaf.germ ⊤ y trivial e
  have hg : IsIdempotentElem g := he.map _
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self g with hu | hu
  · exfalso
    have := (IsLocalRing.residue_ne_zero_iff_isUnit g).2 hu
    exact this (h y)
  · obtain ⟨v, hv⟩ := hu
    have h0 : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg.eq, sub_self]
    calc g = g * (1 - g) * ↑v⁻¹ := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h0, zero_mul]

end Idem

/-- `L` has frames with values in `M₀` étale-locally around every point. -/
def LocFramed {X : Scheme.{u}} (L : SmallEtaleAbelianSheaf X) (M₀ : Type u) [AddCommGroup M₀] :
    Prop :=
  ∀ z : X, ∃ (W : X.Etale) (f : M₀ →+ Γs L W), IsFrame f ∧ z ∈ Set.range W.hom

/-- The sieve of étale objects over `U` on which `L` has a frame with values in `M₀`. -/
def frameSieve {X : Scheme.{u}} (L : SmallEtaleAbelianSheaf X) (M₀ : Type u) [AddCommGroup M₀]
    (U : X.Etale) : Sieve U where
  arrows V _ := ∃ f : M₀ →+ Γs L V, IsFrame f
  downward_closed := by
    rintro V W' g ⟨f, hf⟩ g'
    exact ⟨frRes f g', hf.restrict g'⟩

section Cover

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀]

end Cover

end WeilConjectures.TraceFormula.Finiteness


