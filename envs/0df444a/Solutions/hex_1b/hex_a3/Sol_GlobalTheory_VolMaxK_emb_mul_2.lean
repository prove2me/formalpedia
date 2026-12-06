-- Prove2me | solution 2 for GlobalTheory.VolMaxK.emb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:23.326494+00:00
-- url     : https://prove2.me/submissions/6eda4773-4f02-4919-a8a6-ad23cc607114

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
import Theorems.hex_33.hex_9f.Thm_GlobalTheory_VolMaxK_uMat_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_e8.Thm_GlobalTheory_BlockEmbedding_blk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
namespace GlobalTheory.VolMaxK
theorem _root_.solution {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1))
    (x y : UJ (allPos p) × UJ (allPos q)) : emb e hJ (x * y) = emb e hJ x * emb e hJ y := by
  apply Subtype.ext
  apply Units.ext
  show uMat (emb e hJ (x * y)) = uMat (emb e hJ x) * uMat (emb e hJ y)
  rw [uMat_emb, uMat_emb, uMat_emb, blk_mul]
  rfl
end GlobalTheory.VolMaxK
