-- Prove2me | solution 1 for CompanionTheory.WaveGrid.nq_onCut_neg_thirty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:37:58.804045+00:00
-- url     : https://prove2.me/submissions/2742b126-0cc2-41cc-8045-80a5418c5788

import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_63.hex_8c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_QwBound
import Definitions.hex_57.hex_1b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_PstMul
import Definitions.hex_92.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NQText
import Theorems.hex_87.hex_9c.Thm_P2M_CompanionTheory_WaveGrid_P__OK_a24439c9aa77
import Theorems.hex_03.hex_66.Thm_P2M_CompanionTheory_WaveGrid_lamData__f08279d150cc
import Theorems.hex_78.hex_e5.Thm_CompanionTheory_WaveGrid_nq_onCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Finset
namespace CompanionTheory.WaveGrid
theorem _root_.solution :
    0 < (M.qC P₀ ((-30 : ℝ) : ℂ)).re ∧
      GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid.Pst P₀.k P₀.r lam₀ 1 (-30) *
          GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid.Pst P₀.k P₀.r lam₀ 1 (-30 + 1) ≤
        40 ^ (8 * P₀.r + 20) / (P₀.T * P₀.T') * (M.qC P₀ ((-30 : ℝ) : ℂ)).re :=
  nq_onCut P₀ P₀_OK 1 le_rfl (by show 1 ≤ 2; norm_num) (by show 2 ≤ 2; norm_num) lam₀ 1 2 40 lamData₀ (-30)
    (Or.inl ⟨by simp [P₀]; norm_num, by simp [P₀]; norm_num⟩)
end CompanionTheory.WaveGrid
