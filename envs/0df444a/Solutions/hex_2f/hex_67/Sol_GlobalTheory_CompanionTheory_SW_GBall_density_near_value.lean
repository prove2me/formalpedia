-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GBall.density_near_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:46.737538+00:00
-- url     : https://prove2.me/submissions/f41ee6f7-98c0-4a4d-bb45-4fbf1995259a

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Theorems.hex_de.hex_67.Thm_GlobalTheory_CompanionTheory_SW_GBall_local_quadratic_density_bound_at_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.SW.GBall
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → Valued.v (2 : Fv F v) = 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (Fv F v)), B.IsSymm → (∀ i j, B i j ∈ v.adicCompletionIntegers F) → Valued.v B.det = 1 → ∀ M : ℕ, Fintype.card ι = 2 * M → 3 ≤ M → ∀ s : Fv F v, s ∈ v.adicCompletionIntegers F → s ≠ 0 → ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) ∧ ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} → (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by
  intro F _ _ v lam hstd h2 ι _ _ B hsym hB hdet M hc hM s hs hs0
  have hvs0 : Valued.v s ≠ 0 := (Valuation.ne_zero_iff _).mpr hs0
  have hL : Valued.v s = WithZero.exp (WithZero.log (Valued.v s)) := (WithZero.exp_log hvs0).symm
  have hle : WithZero.log (Valued.v s) ≤ 0 := by
    have h1 : WithZero.exp (WithZero.log (Valued.v s)) ≤ WithZero.exp (0 : ℤ) := by
      rw [← hL, WithZero.exp_zero]; exact hs
    exact WithZero.exp_le_exp.mp h1
  refine local_quadratic_density_bound_at_level hstd h2 B hsym hB hdet M hc hM (WithZero.log (Valued.v s)).natAbs s hs hs0 ?_
  rw [hL, WithZero.exp_le_exp, WithZero.log_exp]
  omega
end GlobalTheory.CompanionTheory.SW.GBall
