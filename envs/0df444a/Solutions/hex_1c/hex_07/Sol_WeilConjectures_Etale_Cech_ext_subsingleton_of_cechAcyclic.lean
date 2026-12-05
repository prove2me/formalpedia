-- Prove2me | solution 1 for WeilConjectures.Etale.Cech.ext_subsingleton_of_cechAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:27.625487+00:00
-- url     : https://prove2.me/submissions/388991f8-5c82-4109-9410-92d968ba478c

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Theorems.hex_bd.hex_d7.Thm_WeilConjectures_Etale_Cech_surjective_of_cechAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Cech.ext_subsingleton_of_cechAcyclic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

variable (J : GrothendieckTopology C)

variable {J}

section Cartan

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

variable (D : CartanData J)

variable {D}

/-- Čech-acyclic sheaves are acyclic when Čech-acyclic embeddings exist -/
theorem _root_.solution (hemb : HasCechAcyclicEmbedding D) (p : ℕ) :
    ∀ F : Sheaf J AddCommGrpCat.{u + 1}, CechAcyclicFor D F →
      ∀ U ∈ D.𝔅, Subsingleton (Ext (freeSheaf J U) F (p + 1)) := by
  induction p with
  | zero =>
    intro F hF U hU
    obtain ⟨G, ι, hι, hG, -⟩ := hemb F
    have hS := embSeq_shortExact ι
    have : Injective (embSeq ι).X₂ := hG
    refine ⟨fun x y ↦ ?_⟩
    have key : ∀ z : Ext (freeSheaf J U) F 1, z = 0 := fun z ↦ by
      obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Ext.eq_zero_of_injective _)
        (zero_add 1)
      obtain ⟨g, hg⟩ := surjective_of_cechAcyclic ι hF hU
        (extFreeZeroEquiv J U (cokernel ι) z₃)
      let x₂ : Ext (freeSheaf J U) G 0 := (extFreeZeroEquiv J U G).symm g
      have hz : z₃ = x₂.comp (Ext.mk₀ (embSeq ι).g) (add_zero 0) := by
        apply (extFreeZeroEquiv J U (cokernel ι)).injective
        rw [extFreeZeroEquiv_comp J x₂ (cokernel.π ι), Equiv.apply_symm_apply, hg]
      rw [← hz₃, hz, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    rw [key x, key y]
  | succ p ih =>
    intro F hF U hU
    obtain ⟨G, ι, hι, hG, hGc⟩ := hemb F
    have hS := embSeq_shortExact ι
    have : Injective (embSeq ι).X₂ := hG
    have hQ : Subsingleton (Ext (freeSheaf J U) (embSeq ι).X₃ (p + 1)) :=
      ih _ (cechAcyclicFor_cokernel ι hF hGc) U hU
    refine ⟨fun x y ↦ ?_⟩
    have key : ∀ z : Ext (freeSheaf J U) F (p + 1 + 1), z = 0 := fun z ↦ by
      obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Ext.eq_zero_of_injective _) rfl
      rw [← hz₃, Subsingleton.elim z₃ 0, Ext.zero_comp]
    rw [key x, key y]

end Cartan

end WeilConjectures.Etale.Cech
end

end
