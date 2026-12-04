-- Prove2me | solution 1 for PIW.NormChiNBi.term_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:28.6382+00:00
-- url     : https://prove2.me/submissions/3c9e5eb0-5087-463a-a0b0-b2c5d13c69de

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_f9.hex_71.Thm_P2M_PIW_NormChiNBi_fmat_mul__a864771a7962
import Theorems.hex_fe.hex_4c.Thm_PIW_NormChiNBi_kset_mem
import Theorems.hex_28.hex_9c.Thm_PIW_NormChiNBi_kset_inv
import Theorems.hex_46.hex_cf.Thm_PIW_NormChiNBi_hA_left_inv
import Theorems.hex_34.hex_f7.Thm_PIW_NormChiNBi_hA_add_left
import Theorems.hex_05.hex_0f.Thm_PIW_NormChiNBi_hA_sub_right
import Theorems.hex_ab.hex_42.Thm_PIW_NormChiNBi_hA_inAt_left
import Theorems.hex_32.hex_ce.Thm_PIW_NormChiNBi_hA_inAt_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution (g : ℕ) {κ k₁ k₂ : I.Gf} (hκ : κ ∈ I.Kset) (h₁ : k₁ ∈ I.Kset) (h₂ : k₂ ∈ I.Kset)
    {f v : VA I} (hf : f ∈ I.Lf) (hv : v ∈ I.Lf)
    (c₁ : InAt I g g (I.fmat k₁⁻¹ *ᵥ f - f)) (c₂ : InAt I g g (I.fmat k₂ *ᵥ v - v)) :
    ∃ t ∈ IntAf I.F I.E, hA I f (I.fmat (k₁ * κ * k₂) *ᵥ v) =
      hA I f (I.fmat κ *ᵥ v) + (g : I.E ⊗[I.F] Af I.F) * t := by
  have hk₁ := kset_inv I h₁
  have hκ' := kset_inv I hκ
  have hw₁ : I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v) ∈ I.Lf := kset_mem I hκ (kset_mem I h₂ hv)
  have hd₁ : I.fmat k₁⁻¹ *ᵥ f - f ∈ I.Lf := sub_mem (kset_mem I hk₁ hf) hf
  have hd₂ : I.fmat k₂ *ᵥ v - v ∈ I.Lf := sub_mem (kset_mem I h₂ hv) hv
  have hw₂ : I.fmat κ⁻¹ *ᵥ f ∈ I.Lf := kset_mem I hκ' hf
  obtain ⟨t₁, ht₁, e₁⟩ := hA_inAt_left I c₁ hd₁ hw₁
  obtain ⟨t₂, ht₂, e₂⟩ := hA_inAt_right I c₂ hw₂ hd₂
  refine ⟨t₁ + t₂, add_mem ht₁ ht₂, ?_⟩
  have s₁ : hA I f (I.fmat (k₁ * κ * k₂) *ᵥ v) =
      hA I (I.fmat k₁⁻¹ *ᵥ f) (I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v)) := by
    rw [fmat_mul', fmat_mul', ← mulVec_mulVec, ← mulVec_mulVec, hA_left_inv I k₁]
  have s₂ : hA I (I.fmat k₁⁻¹ *ᵥ f) (I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v)) =
      hA I f (I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v)) + hA I (I.fmat k₁⁻¹ *ᵥ f - f) (I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v)) := by
    rw [← hA_add_left]
    congr 1
    abel
  have s₃ : hA I f (I.fmat κ *ᵥ (I.fmat k₂ *ᵥ v)) =
      hA I f (I.fmat κ *ᵥ v) + hA I (I.fmat κ⁻¹ *ᵥ f) (I.fmat k₂ *ᵥ v - v) := by
    rw [← hA_left_inv I κ, mulVec_sub, hA_sub_right]
    ring
  rw [s₁, s₂, s₃, e₁, e₂]
  ring
end PIW.NormChiNBi
