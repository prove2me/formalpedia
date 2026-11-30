-- Prove2me | solution 1 for LevelTowerAlt.tor_le_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:01.162517+00:00
-- url     : https://prove2.me/submissions/a96b082f-80ff-4bb1-8336-66512824589c

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_07.hex_27.Thm_LevelTowerAlt_span_I_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
namespace LevelTowerAlt
theorem _root_.solution (s : Ψ ⊕ Ψ) : A.tor s ≤ A.eig s := inf_le_inf_right _ (span_I_le A)
end LevelTowerAlt
