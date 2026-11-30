-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:21.13117+00:00
-- url     : https://prove2.me/submissions/848acf99-d271-4a5a-8bb0-f6b3d898f2bc

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_61.hex_6a.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_anti
import Theorems.hex_51.hex_36.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_mul
import Theorems.hex_64.hex_10.Thm_GlobalTheory_CompanionTheory_ChartAlg_one_mem_pdP_zero
import Theorems.hex_99.hex_51.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
variable {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (f : R →+* B) (δ : DividedPowers (I.map f)) (h : IsDPMorphism γ δ f) (r : ℕ) :
    pdP δ r = (pdP γ r).map f := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 fun x hx => dividedPowerFiltration_map h r hx)
  refine Ideal.span_le.2 ?_
  rintro _ ⟨l, hl, hr, rfl⟩
  have key : ∀ l : List (ℕ × B), (∀ q ∈ l, q.2 ∈ I.map f) →
      (l.map fun q => δ.dpow q.1 q.2).prod ∈ (pdP γ (l.map Prod.fst).sum).map f := by
    intro l
    induction l with
    | nil =>
      intro _
      have := Ideal.mem_map_of_mem f (one_mem_pdP_zero γ)
      simpa using this
    | cons q l ih =>
      intro hq
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h1 := Ideal.mul_mem_mul (dpow_mem_map γ f δ h (hq q (by simp)) q.1)
        (ih fun q' h' => hq q' (by simp [h']))
      rw [← Ideal.map_mul] at h1
      exact Ideal.map_mono (dividedPowerFiltration_mul γ _ _) h1
  exact Ideal.map_mono (dividedPowerFiltration_anti γ hr) (key l hl)
end GlobalTheory.CompanionTheory.ChartAlg
