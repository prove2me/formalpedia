-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_perm_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:59.073831+00:00
-- url     : https://prove2.me/submissions/d9ff4d07-43e2-4e2d-bf9c-caa27e392d7f

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution (φ g : Fin m → Fin N) (hφ : Function.Injective φ)
    (h : Set.range φ ⊆ Set.range g) : ∃ σ : Equiv.Perm (Fin m), φ = g ∘ σ := by
  choose σ₀ hσ₀ using fun i => Set.mem_range.mp (h (Set.mem_range_self i))
  have hinj : Function.Injective σ₀ := fun a b hab => hφ (by rw [← hσ₀ a, ← hσ₀ b, hab])
  refine ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  funext i
  exact (hσ₀ i).symm
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
