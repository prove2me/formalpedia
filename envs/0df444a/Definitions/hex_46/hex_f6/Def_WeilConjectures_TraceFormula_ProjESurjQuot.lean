-- Prove2me | Definitions.hex_46.hex_f6.Def_WeilConjectures_TraceFormula_ProjESurjQuot
-- name    : WeilConjectures_TraceFormula_ProjESurjQuot
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:08.285505+00:00
-- url     : https://prove2.me/theorems/46f6404c-beab-5c96-8706-41ba5448db7f
-- title:
--   Residue fields under a surjective local map
-- statement:
--   For a surjective local homomorphism $\varphi$, the induced map of residue fields is bijective and the square of residue maps is a pullback.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_f9.Def_WeilConjectures_P1Proper_OShLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue fields under a surjective local map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith

universe u

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  (φ : A →+* B) (hφ : Function.Surjective φ)

include hφ in
lemma bijective_residueField_map :
    haveI : IsLocalHom φ := (IsLocalHom.of_surjective φ hφ)
    Function.Bijective (IsLocalRing.ResidueField.map φ) := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨IsLocalRing.residue A a, IsLocalRing.ResidueField.map_residue φ a⟩

include hφ in

lemma isPullback_residue :
    have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
    IsPullback (ικ B) (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map φ)))
      (Spec.map (CommRingCat.ofHom φ)) (ικ A) := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  let e := RingEquiv.ofBijective _ (bijective_residueField_map φ hφ)
  let ψ := Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map φ))
  have hψ : IsIso ψ := by
    have : IsIso (CommRingCat.ofHom (IsLocalRing.ResidueField.map φ)) :=
      (RingEquiv.toCommRingCatIso e).isIso_hom
    infer_instance
  have hmono : Mono (Spec.map (CommRingCat.ofHom φ)) := by
    have : Epi (CommRingCat.ofHom φ) := ConcreteCategory.epi_of_surjective _ hφ
    exact Scheme.Spec.map_mono (CommRingCat.ofHom φ).op
  have hsq : ικ B ≫ Spec.map (CommRingCat.ofHom φ) = ψ ≫ ικ A := by
    simp only [ικ, ψ, ← Spec.map_comp]
    congr 1
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq (fun s ↦ s.snd ≫ inv ψ) ?_ ?_ ?_)
  · intro s
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom φ)), Category.assoc, Category.assoc, hsq,
      IsIso.inv_hom_id_assoc]
    exact s.condition.symm
  · intro s
    simp
  · intro s m _ h₂
    rw [← h₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end WeilConjectures.TraceFormula.Proj


