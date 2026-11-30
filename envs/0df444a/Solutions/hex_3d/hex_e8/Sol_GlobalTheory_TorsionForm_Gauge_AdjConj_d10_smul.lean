-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.d10_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:14.71738+00:00
-- url     : https://prove2.me/submissions/79f9843c-e879-41c1-98dd-eec9dded827e

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
import Theorems.hex_82.hex_85.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_smul_decomp
import Theorems.hex_03.hex_3a.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_vector
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_TorsionForm_Pullback_dz_real_smul
import Theorems.hex_92.hex_16.Thm_GlobalTheory_TorsionForm_Pullback_dz_smul_I


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.AdjConj
theorem _root_.solution {m : ℕ} (f : Pt E g → Ext m) (P v : Pt E g) (z : ℂ) :
    d10 f P (z • v) = z • d10 f P v := by
  rw [smul_decomp z v, Pullback.dz_add_vector, Pullback.dz_real_smul, Pullback.dz_real_smul, Pullback.dz_smul_I,
    smul_decomp z (d10 f P v)]
end GlobalTheory.TorsionForm.Gauge.AdjConj
