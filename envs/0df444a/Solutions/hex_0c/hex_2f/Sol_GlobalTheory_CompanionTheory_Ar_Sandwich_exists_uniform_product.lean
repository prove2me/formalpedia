-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_uniform_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:05.824815+00:00
-- url     : https://prove2.me/submissions/93a390e1-eb5a-4a3b-98ec-4d94c59158cb

import Mathlib
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorDenominator
import Theorems.hex_6a.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_uniform_factor
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_commute_opRing
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_commute_scal
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
open NumberField Polynomial GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E]
private theorem mem_eigSp_iff_geometry {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V]
    (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω) (v : V) :
    v ∈ eigSp ρ σ ↔ ∀ a, ρ a v = σ a • v := by
  simp [eigSp, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
end GlobalTheory.CompanionTheory.Ar.Sandwich
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open NumberField Polynomial GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution (W : Finset (𝓞 E)) :
    ∃ x : 𝓞 E, x ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] (V : Type) [AddCommGroup V] [Module Ω V]
      (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω),
      ∃ T ∈ opRing ρ σ, (∀ w ∈ W, (ρ w - scal V σ w) * T = 0) ∧ ∀ v ∈ eigSp ρ σ, T v = σ x • v := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    intro Ω _ V _ _ ρ σ
    exact ⟨1, (opRing ρ σ).one_mem, by simp, fun v _ => by simp⟩
  | @insert a W' ha ih =>
    obtain ⟨x', hx', hT'⟩ := ih
    obtain ⟨xa, hxa, hTa⟩ := exists_uniform_factor a
    refine ⟨xa * x', mul_ne_zero hxa hx', ?_⟩
    intro Ω _ V _ _ ρ σ
    obtain ⟨T', hT'm, hT'k, hT'e⟩ := hT' Ω V ρ σ
    obtain ⟨Ta, hTam, hTak, hTae⟩ := hTa Ω V ρ σ
    refine ⟨Ta * T', (opRing ρ σ).mul_mem hTam hT'm, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · rw [← mul_assoc, hTak, zero_mul]
      · have hc : Commute (ρ w - scal V σ w) Ta :=
          (commute_opRing hTam w).symm.sub_left (commute_scal σ w Ta)
        rw [← mul_assoc, hc.eq, mul_assoc, hT'k w hw', mul_zero]
    · intro v hv
      have hva : ρ a v = σ a • v := (mem_eigSp_iff_geometry ρ σ v).1 hv a
      change Ta (T' v) = _
      rw [hT'e v hv, map_smul, hTae v hva, smul_smul, map_mul, mul_comm (σ xa)]
end GlobalTheory.CompanionTheory.Ar.Sandwich
