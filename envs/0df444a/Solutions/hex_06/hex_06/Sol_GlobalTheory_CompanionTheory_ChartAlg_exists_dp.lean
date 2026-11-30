-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.exists_dp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:56.720144+00:00
-- url     : https://prove2.me/submissions/9abb9700-97af-42f5-a387-d7dc9fd4d7bc

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_CompanionTheory_ChartAlg_hasDP_of_mem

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
variable {B : Type} [CommRing B]
variable (J : Ideal B) (h : ∀ x ∈ J, HasDP J x)
variable {J h}
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I) (f : R →+* B)
    (hn : ∀ n : ℕ, n ≠ 0 → ∀ x : B, (n : B) * x = 0 → x = 0) :
    ∃ δ : DividedPowers (I.map f), IsDPMorphism γ δ f := by
  refine ⟨dpExt (I.map f) (fun x hx => hasDP_of_mem γ f hx) hn, ?_⟩
  refine ⟨le_rfl, fun {n} a ha => ?_⟩
  refine dpOf_eq hn (Ideal.mem_map_of_mem f ha) ?_
  rw [← map_natCast f, ← map_mul, γ.factorial_mul_dpow_eq_pow ha, map_pow]
end GlobalTheory.CompanionTheory.ChartAlg
