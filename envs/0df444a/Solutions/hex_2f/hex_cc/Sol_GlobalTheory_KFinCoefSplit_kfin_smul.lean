-- Prove2me | solution 1 for GlobalTheory.KFinCoefSplit.kfin_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:03.414617+00:00
-- url     : https://prove2.me/submissions/840df729-c2bd-48c9-a03f-b7e8ceca215f

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
import Definitions.hex_72.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrep
import Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KfinCoefMulSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.KFinCoefSplit
variable {k r : ℕ}
namespace GlobalTheory.KFinCoefSplit
theorem _root_.solution {R : Rep k r} (a : ℂ) {v : R.H} (hv : R.KFin v) : R.KFin (a • v) := by
  obtain ⟨S, hfd, hv, hst⟩ := hv
  exact ⟨S, hfd, S.smul_mem a hv, hst⟩
end GlobalTheory.KFinCoefSplit
