-- Prove2me | solution 1 for GlobalTheory.LagrFormLine.yform_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:59:51.981489+00:00
-- url     : https://prove2.me/submissions/b60861eb-f21f-44a4-af96-012bf6bdd308

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Theorems.hex_f4.hex_f4.Thm_GlobalTheory_LagrFormLine_exists_form
import Theorems.hex_25.hex_89.Thm_GlobalTheory_LagrFormLine_lagCo_isotropic
import Theorems.hex_ec.hex_85.Thm_GlobalTheory_LagrFormLine_finrank_lagCo
import Theorems.hex_1d.hex_ae.Thm_GlobalTheory_LagrInvForm_proportional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel
namespace GlobalTheory.LagrFormLine
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] [Invertible (2 : k)] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (E : Type) [Field E] [Algebra k E] [TopologicalSpace E] [IsModuleTopology k E] (c : E →ₐ[k] E) (δ : E), IsQuad c δ →
  ∀ ψ : AddChar k ℂ, Continuous ψ → (∀ t, ‖ψ t‖ = 1) → ψ ≠ 1 →
  ∀ (α β ν κ : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ξ : E) (JA : Matrix α α E) (JB : Matrix β β E) (co : Darboux (symp c ξ JA JB) κ) (Cy : Matrix β ν E), IsLagr c JB Cy →
    (∃ l, IsYForm c ψ co Cy l) ∧ ∀ l₁ l₂, IsYInv c ψ co Cy l₁ → IsYForm c ψ co Cy l₂ → ∃ z : ℂ, ∀ φ ∈ SB (κ → k), l₁ φ = z * l₂ φ := by
  intro k _ _ _ _ _ _ E _ _ _ _ c δ _ ψ hψ _ hψ1 α β ν κ _ _ _ _ _ _ _ ξ JA JB co Cy hC
  have hiso := lagCo_isotropic co hC.1
  have hdim := finrank_lagCo co hC
  have hinv : ∀ l, IsYInv c ψ co Cy l → ∀ w ∈ lagCo co Cy, ∀ φ ∈ SB (κ → k), l (schr ψ w φ) = l φ := by
    rintro l hl _ ⟨z, rfl⟩ φ hφ
    exact hl z φ hφ
  refine ⟨?_, fun l₁ l₂ h₁ h₂ => GlobalTheory.LagrInvForm.proportional k ψ hψ hψ1 κ _ hiso hdim l₁ l₂ (hinv _ h₁) (hinv _ h₂.1) h₂.2⟩
  obtain ⟨l, h1, h2⟩ := exists_form k ψ hψ hψ1 κ _ hiso hdim
  exact ⟨l, fun z φ hφ => h1 _ ⟨z, rfl⟩ φ hφ, h2⟩
end GlobalTheory.LagrFormLine
