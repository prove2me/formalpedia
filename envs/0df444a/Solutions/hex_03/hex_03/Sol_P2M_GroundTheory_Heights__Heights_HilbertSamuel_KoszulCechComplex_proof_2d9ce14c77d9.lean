-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_proof_2d9ce14c77d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:57.260709+00:00
-- url     : https://prove2.me/submissions/954998fd-7d84-443d-9ae5-02e252764e49

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_2e.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42
import Theorems.hex_63.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573
import Theorems.hex_ed.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_kosD_00156c6db2a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open KoszulCech KoszulCechComplex
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace KoszulCechComplex
theorem _root_.solution : KoszulCechComplex.Statement := by
  intro S _ K _ _ ι _ _ V α R z hz c p n
  exact ⟨kosD_mem_kosPart hz c p n, kosCech_kosD (fun j => LinearMap.mem_ker.mp (hz j).2) p n,
    kosD_kosD z p n⟩
end KoszulCechComplex
end GroundTheory.Heights₂.Heights.HilbertSamuel
