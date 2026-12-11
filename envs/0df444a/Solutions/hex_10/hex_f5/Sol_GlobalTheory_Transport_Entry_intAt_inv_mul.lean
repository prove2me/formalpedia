-- Prove2me | solution 1 for GlobalTheory.Transport.Entry.intAt_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:48.469586+00:00
-- url     : https://prove2.me/submissions/4d5c46bc-e1f9-45e2-b9d3-e3fe4fff3fa4

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_d8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCharDetEqOneOfCongrOneModPow
import Definitions.hex_27.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvOfNear
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e7.hex_f3.Thm_Formalism_L2_Col_qth_intAt_iff
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Entry
open NumberField IsDedekindDomain Matrix
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {a b : ℕ}
namespace GlobalTheory.Transport.Entry
theorem _root_.solution {c z : E} (hc : c ≠ 0) (h : P.valuation E z ≤ P.valuation E c) : IntAt P (c⁻¹ * z) := by
  rw [qth_intAt_iff, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ h zero_le'
end GlobalTheory.Transport.Entry
