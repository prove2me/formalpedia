-- Prove2me | solution 1 for CompanionTheory.WaveGrid.grids_text
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:08.057479+00:00
-- url     : https://prove2.me/submissions/7d1adad4-ae1a-4957-9618-dc9e74ccb46a

import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_04.hex_4f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_ProgYInjective
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
import Theorems.hex_c9.hex_af.Thm_P2M_CompanionTheory_WaveGrid_one_le_grid__be6262a1cbd7
import Theorems.hex_b1.hex_13.Thm_CompanionTheory_WaveGrid_gridY_cut
import Theorems.hex_9a.hex_65.Thm_CompanionTheory_WaveGrid_freeBound_text
import Theorems.hex_c8.hex_dc.Thm_CompanionTheory_WaveGrid_liftGrid_of_sep
import Theorems.hex_d9.hex_37.Thm_CompanionTheory_WaveGrid_waveGrid_of_sep
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_1e.hex_d3.Thm_GroundTheory_BlockD_FourierDecayAlt_WaveGridLiftGrid_progY_card
import Theorems.hex_60.hex_e8.Thm_GroundTheory_BlockD_FourierDecayAlt_WaveGridLiftGrid_progY_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace CompanionTheory.WaveGrid
theorem _root_.solution (p : KB.Pl P Wp Wq) (K N : ℕ) (hKN : K ≤ N) (lam : ℕ → ℝ) (c g b : ℝ)
    (hL : PairData P p.l0 lam c g b) (hlen : 5 * ((N * (2 * P.r + 1) : ℕ) : ℝ) ≤ |P.u p.l0 - P.u' p.l0|) :
    TBBx5.WaveGrid p (Pst P.k P.r lam c) (gridY P p.l0 N) (gridΛ P b N) K N ∧
      TBBx5.LiftGrid p (Pst P.k P.r lam c) (gridY P p.l0 N) (gridΛ P b N) K N := by
  have hY := gridY_cut P p.l0 N hlen
  have hsep := progY_sep (2 - max (P.u p.l0) (P.u' p.l0)) (N * (2 * P.r + 1))
  have hcard : N - K + K * (2 * P.r + 1) ≤ (gridY P p.l0 N).card := by
    unfold gridY
    rw [progY_card]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKN
    rw [Nat.add_sub_cancel_left]
    nlinarith [Nat.zero_le (j * P.r)]
  have hF := freeBound_text p K N lam c g b hL hlen
  have hB : 0 ≤ gridΛ P b N := le_trans zero_le_one (one_le_gridΛ P b N)
  exact ⟨waveGrid_of_sep p _ _ _ K N hB hY hsep hcard hF, liftGrid_of_sep p _ _ _ K N hB hY hsep hcard hF⟩
end CompanionTheory.WaveGrid
