-- Prove2me | solution 1 for GlobalTheory.LawTrace.tr_law
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:23:19.913718+00:00
-- url     : https://prove2.me/submissions/0f848e79-4aa7-480e-b59a-84d05161353e

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_6d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_LawTrace_support_term_finite
import Theorems.hex_83.hex_39.Thm_GlobalTheory_LawTrace_term_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR
open GlobalTheory GlobalTheory.LawTrace
variable {G Γ W : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W]
  (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ)
variable {ι ρ J χ}
theorem solution {y : G} (hf : Finite (Bridge.stab ι J y)) (P : W) (γ₀ : Γ) (x : G) (k : J) :
    tr ι ρ J χ y P (ι γ₀ * x * k) = ((χ k : ℂˣ) : ℂ) • ρ γ₀ (tr ι ρ J χ y P x) := by
  unfold tr
  rw [← finsum_comp_equiv (Equiv.mulLeft γ₀)]
  simp only [Equiv.coe_mulLeft, term_mul]
  let L : W →ₗ[ℂ] W := ((χ k : ℂˣ) : ℂ) • ρ γ₀
  change ∑ᶠ γ, L (term ι ρ J χ y x P γ) = L (∑ᶠ γ, term ι ρ J χ y x P γ)
  exact (map_finsum L (support_term_finite hf x P)).symm
