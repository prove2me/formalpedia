-- Prove2me | solution 1 for CompanionTheory.WaveGrid.nq_moved_example
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:11:04.975812+00:00
-- url     : https://prove2.me/submissions/4710c991-aba1-47b4-b906-256ae2632136

import Definitions.hex_92.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NQText
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Theorems.hex_fb.hex_60.Thm_CompanionTheory_WaveGrid_LamData_toPair
import Theorems.hex_bd.hex_c1.Thm_CompanionTheory_WaveGrid_MovedData_toPair
import Theorems.hex_fe.hex_48.Thm_CompanionTheory_WaveGrid_nq_onCut_pair
import Theorems.hex_c9.hex_54.Thm_P2M_CompanionTheory_WaveGrid_P__OK_75fc07c09722
import Theorems.hex_ba.hex_49.Thm_P2M_CompanionTheory_WaveGrid_movedData__c0af71514bc2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid
theorem _root_.solution :
    0 < (M.qC P₁ ((-10 : ℝ) : ℂ)).re ∧
      Pst P₁.k P₁.r lam₀ 1 (-10) * Pst P₁.k P₁.r lam₀ 1 (-10 + 1) ≤
        40 ^ (8 * P₁.r + 20) / (P₁.T * P₁.T') * (M.qC P₁ ((-10 : ℝ) : ℂ)).re :=
  nq_onCut_pair P₁ P₁_OK 2 (by norm_num) (by show 2 ≤ 2; norm_num) (by show 2 ≤ 2; norm_num) lam₀ 1 2 40
    movedData₁.toPair (-10) (Or.inl ⟨by simp [P₁]; norm_num, by simp [P₁]; norm_num⟩)
end CompanionTheory.WaveGrid
