-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.wt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:54:12.401127+00:00
-- url     : https://prove2.me/submissions/d8da121e-3257-4080-8609-06e1e01b181f

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution (M : ℕ) (τ : InfinitePlace F → ℂ) {T : ℝ} (h0 : ∀ w, 0 ≤ (τ w).im)
    (hT : ∀ w, (τ w).im ≤ T) :
    wt M τ ≤ Real.sqrt T ^ (Fintype.card (InfinitePlace F) * M) := by
  unfold wt
  calc ∏ w, Real.sqrt (τ w).im ^ M ≤ ∏ _w : InfinitePlace F, Real.sqrt T ^ M :=
        Finset.prod_le_prod (fun w _ => by positivity)
          (fun w _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hT w)) M)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
