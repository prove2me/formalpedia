-- Prove2me | solution 1 for GlobalTheory.TwInputs.SmallField.one_lt_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T09:08:43.692824+00:00
-- url     : https://prove2.me/submissions/1fad7ad0-6535-49a8-a668-83cac177ba99

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_7e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryHeckeCharacterTrivialTamePart
import Definitions.hex_91.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlacesOkOfModEqOne
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeightOneMem
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_47.Thm_Formalism_HC_HostRaw_sixteen_dvd_condN
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.SmallField
namespace GlobalTheory.TwInputs.SmallField
theorem _root_.solution (P : Pre) : 1 < P.host.QS * P.host.q * P.host.d :=
  lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero P.host.condN_ne_zero) P.host.sixteen_dvd_condN)
end GlobalTheory.TwInputs.SmallField
