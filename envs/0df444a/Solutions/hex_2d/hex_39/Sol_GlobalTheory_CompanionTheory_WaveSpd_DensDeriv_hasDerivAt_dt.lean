-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.hasDerivAt_dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:59.224365+00:00
-- url     : https://prove2.me/submissions/6bf057eb-0b3b-4dbd-853c-a2a2f40998ea

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivative
import Theorems.hex_3e.hex_06.Thm_GlobalTheory_CompanionTheory_WaveSpd_DensDeriv_hasDerivAt_time
import Theorems.hex_28.hex_9e.Thm_GlobalTheory_CompanionTheory_WaveSpd_DensDeriv_tD_eq
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
theorem _root_.solution {u : ℝ → Mat n → W} (hu : Sm u) (s : ℝ) {y : Mat n} (hy : y ∈ GLs n) :
    HasDerivAt (fun r => u r y) (dt u s y) s := by
  have h := hasDerivAt_time isOpen_GLs hu s hy
  rwa [← tD_eq isOpen_GLs hu s hy] at h
end GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
