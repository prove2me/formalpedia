-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:52:10.410434+00:00
-- url     : https://prove2.me/submissions/74edbb72-49ff-4245-8648-c514faa0d582

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_CompanionTheory_IwJac_DCoset_conj_mem_iwahori
import Theorems.hex_8f.hex_ea.Thm_GlobalTheory_CompanionTheory_IwJac_DCoset_diagT_conj_tor
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac
namespace GlobalTheory.CompanionTheory.IwJac
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x →
    ∀ a ∈ iwahori k (Fin n), ∀ b ∈ iwahori k (Fin n), ∃ m ∈ nO k n, ∃ c ∈ iwahori k (Fin n),
      a * tor ϖ x * b = m * tor ϖ x * c := by
  intro k _ _ _ _ n ϖ hϖ x hx a ha b hb
  obtain ⟨c, hc, τ, hτ, l, hl, rfl⟩ := GlobalTheory.CompanionTheory.IwahoriDatumGL.fact_up' k n ha
  refine ⟨c, hc, τ * ((tor ϖ x)⁻¹ * l * tor ϖ x) * b,
    mul_mem (mul_mem hτ.1 (DCoset.conj_mem_iwahori hϖ hx hl)) hb, ?_⟩
  obtain ⟨s, rfl⟩ := hτ.2
  calc c * diagT k (Fin n) s * l * tor ϖ x * b
      = c * (tor ϖ x * diagT k (Fin n) s * (tor ϖ x)⁻¹) * l * tor ϖ x * b := by
        rw [DCoset.diagT_conj_tor]
    _ = c * tor ϖ x * (diagT k (Fin n) s * ((tor ϖ x)⁻¹ * l * tor ϖ x) * b) := by group
end GlobalTheory.CompanionTheory.IwJac
