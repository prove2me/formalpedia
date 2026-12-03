-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_statementB_2328896afdcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:25:35.835569+00:00
-- url     : https://prove2.me/submissions/b230df83-e4b2-4e5e-a1bf-c26a6403648b

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_21.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
import Definitions.hex_69.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAmpleCountAlongMultiplesX
import Theorems.hex_d4.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace AmpleCountAlongMultiples
theorem _root_.solution (hBig : NefBigCountAlongMultiples.Statement) (hPk : PackingStatement) :
    G6.StatementB := by
  intro K _ ι _ Ω _ _ y D M P0 II hD hII har hb hM
  obtain ⟨-, Cp, hCp⟩ := hPk K ι Ω y D M (chartLat y M.a) har hb hM.semipos.1
    (fun τ _ hs' c hc' => isIntegral_algebraMap (x := (⟨_, hs' c hc'⟩ : chartRingZ y c)))
  exact NefCountAlongMultiples.le_arithmeticVolume_of_alongMultiples hCp fun ε hε => hBig K ι Ω y D M P0 II hD hII har hb hM ε hε
end AmpleCountAlongMultiples
end GroundTheory.Heights₂.Heights.Targets
