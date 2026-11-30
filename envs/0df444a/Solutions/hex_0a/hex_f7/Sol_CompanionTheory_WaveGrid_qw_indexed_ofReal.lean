-- Prove2me | solution 1 for CompanionTheory.WaveGrid.qw_indexed_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:21:02.460141+00:00
-- url     : https://prove2.me/submissions/b8096513-2b0a-4d17-aacc-4a23b42f77b0

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_63.hex_8c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_QwBound
import Theorems.hex_af.hex_7c.Thm_CompanionTheory_WaveGrid_qw_eq_prod
import Theorems.hex_96.hex_9d.Thm_CompanionTheory_WaveGrid_positioned_map_facW
import Theorems.hex_e0.hex_8a.Thm_CompanionTheory_WaveGrid_ofReal_prod_map
import Theorems.hex_45.hex_42.Thm_CompanionTheory_WaveGrid_qC_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt
namespace CompanionTheory.WaveGrid
theorem _root_.solution (P : M.Par) (w : List C.Letter) (y : ℝ) :
    Wd.qw (M.qC P) (D.positionted w) (y : ℂ) =
      ((I.qpoly P.k P.T P.T' P.u P.u' y * (w.map fun l => fac l y).prod : ℝ) : ℂ) := by
  rw [qw_eq_prod, positioned_map_facW, qC_ofReal, Complex.ofReal_mul]
  congr 1
  exact (ofReal_prod_map w fun l => fac l y).symm
end CompanionTheory.WaveGrid
