-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_Psi_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:11:44.52113+00:00
-- url     : https://prove2.me/submissions/82252116-a707-488a-adc8-7e8bbf407b40

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_orth_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k) {Hs Θs : Submodule E S.V}
    (hH : Hs ≤ orth S (Xplus F)) (hΘ : Θs ≤ Hs)
    (hΘX : Θs ⊔ Xsp F = Th Λ F F' F'' β ⊔ Xsp F) {L : Submodule (𝓞 E) S.V} (hL : L ≤ toO S Hs) :
    Psi Λ F F' F'' β W L ⊔ toO S (Xsp F) = h_Pr L Hs Θs ⊔ toO S (Xsp F) := by
  have hHX : Hs ≤ orth S (Xsp F) := hH.trans (c_orth_anti (c_X_le_Xplus F))
  have hWX : W ≤ orth S (Xsp F) := by
    refine le_trans ?_ (c_orth_anti (c_X_le_Xplus F))
    rw [← hW.1]; exact le_sup_left
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    unfold Psi
    rw [Submodule.span_le]
    rintro s ⟨x, hx, hs, hxs⟩
    rw [← hΘX] at hxs
    obtain ⟨θ, hθ, ξ, hξ, e⟩ := Submodule.mem_sup.1 hxs
    have e1 : s + ξ = x + -θ := by
      have : x = s + (θ + ξ) := by rw [e]; abel
      rw [this]; abel
    have hsH : s + ξ ∈ h_Pr L Hs Θs := by
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; exact Submodule.add_mem_sup hx (neg_mem hθ : -θ ∈ Θs)
      · rw [e1]; exact add_mem (hL hx) (neg_mem (hΘ hθ))
      · refine c_mem_orth.2 fun t ht => ?_
        have h1 : S.hT t ξ = 0 := c_symm0 (c_mem_orth.1 (hHX (hΘ ht)) ξ hξ)
        have h2 : t ∈ Th Λ F F' F'' β ⊔ Xsp F := by rw [← hΘX]; exact Submodule.mem_sup_left ht
        obtain ⟨t₁, ht₁, η, hη, rfl⟩ := Submodule.mem_sup.1 h2
        have h3 : S.hT t₁ s = 0 := c_mem_orth.1 hs.2 t₁ ht₁
        have h4 : S.hT η s = 0 := c_mem_orth.1 (hWX hs.1) η hη
        rw [map_add, h1, add_zero, map_add, LinearMap.add_apply, h3, h4, add_zero]
    have : s = (s + ξ) + -ξ := by abel
    show s ∈ h_Pr L Hs Θs ⊔ toO S (Xsp F)
    rw [this]
    exact Submodule.add_mem_sup hsH (neg_mem hξ : -ξ ∈ Xsp F)
  · refine sup_le ?_ le_sup_right
    rintro sH ⟨h1, h2, h3⟩
    obtain ⟨x, hx, θ, hθ, e⟩ := Submodule.mem_sup.1 h1
    have h4 : sH ∈ W ⊔ Xsp F := by rw [hW.1]; exact hH h2
    obtain ⟨w, hw, ξ, hξ, e2⟩ := Submodule.mem_sup.1 h4
    have hwTh : w ∈ orth S (Th Λ F F' F'' β) := by
      refine c_mem_orth.2 fun t₁ ht₁ => ?_
      have h5 : t₁ ∈ Θs ⊔ Xsp F := by rw [hΘX]; exact Submodule.mem_sup_left ht₁
      obtain ⟨t, ht, η, hη, rfl⟩ := Submodule.mem_sup.1 h5
      have k1 : S.hT η w = 0 := c_mem_orth.1 (hWX hw) η hη
      have k2 : S.hT t sH = 0 := c_mem_orth.1 h3 t ht
      have k3 : S.hT t ξ = 0 := c_symm0 (c_mem_orth.1 (hHX (hΘ ht)) ξ hξ)
      rw [← e2, map_add, k3, add_zero] at k2
      rw [map_add, LinearMap.add_apply, k1, k2, add_zero]
    have hwP : w ∈ Psi Λ F F' F'' β W L := by
      apply Submodule.subset_span
      refine ⟨x, hx, ⟨hw, hwTh⟩, ?_⟩
      rw [← hΘX]
      have : x - w = -θ + ξ := by
        have : x = sH - θ := by rw [← e]; abel
        rw [this, ← e2]; abel
      rw [this]
      exact Submodule.add_mem_sup (neg_mem hθ) hξ
    rw [← e2]
    exact Submodule.add_mem_sup hwP hξ
end Formalism.MainNotions.LatticeGluingRadicals
