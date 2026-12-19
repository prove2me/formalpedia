-- Prove2me | solution 1 for P2M_GlobalTheory_KZ_AutoPin_cg_sub__428d648d9575
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:36:30.695522+00:00
-- url     : https://prove2.me/submissions/1e7408b6-548c-4e75-95b5-6a57a13d0627

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_53.hex_18.Thm_P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_52.Thm_P2M_Formalism_FG_CongrVAux_norm_sub_le_max__2892e70044d6
import Theorems.hex_41.hex_3c.Thm_P2M_Formalism_LT_CongrP_norm_sub_le_max__70c360a457a8
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution {k : ℕ} {a b a' b' : Qbar l} (h : Cg k a b) (h' : Cg k a' b') : Cg k (a - a') (b - b') := by
  unfold Cg at *
  calc ‖a - a' - (b - b')‖ = ‖(a - b) - (a' - b')‖ := by ring_nf
    _ ≤ max ‖a - b‖ ‖a' - b'‖ := norm_sub_le_max' _ _
    _ ≤ _ := max_le h h'
end GlobalTheory.KZ.AutoPin
