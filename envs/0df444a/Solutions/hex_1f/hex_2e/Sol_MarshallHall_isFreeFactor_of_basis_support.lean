-- Prove2me | solution 1 for MarshallHall.isFreeFactor_of_basis_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:05.790727+00:00
-- url     : https://prove2.me/submissions/146c346f-06c9-4f95-b310-fd8bfe84ac5f

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Theorems.hex_ac.hex_8b.Thm_MarshallHall_repr_subsetBasisHom
import Theorems.hex_44.hex_f1.Thm_MarshallHall_generatedByBasis_isFreeFactor
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution {X K : Type u} [Group K]
    (H : Subgroup K) (B : FreeGroupBasis X K) (Y : Set X)
    (hY : ∀ y : Y, B y ∈ H)
    (hH : ∀ h : H, ∃ w : FreeGroup Y,
      B.repr (h : K) = FreeGroup.map (fun y : Y => (y : X)) w) :
    IsFreeFactor H := by
  have hle : generatedByBasis B Y ≤ H := by
    apply (Subgroup.closure_le H).2
    rintro _ ⟨y, hy, rfl⟩
    exact hY ⟨y, hy⟩
  have hge : H ≤ generatedByBasis B Y := by
    intro h hh
    obtain ⟨w, hw⟩ := hH ⟨h, hh⟩
    let z : generatedByBasis B Y := subsetBasisHom B Y w
    have hz : (z : K) = h := by
      apply B.repr.injective
      rw [repr_subsetBasisHom, hw]
    rw [← hz]
    exact z.property
  have heq : H = generatedByBasis B Y := le_antisymm hge hle
  simpa [heq] using generatedByBasis_isFreeFactor B Y
end MarshallHall
