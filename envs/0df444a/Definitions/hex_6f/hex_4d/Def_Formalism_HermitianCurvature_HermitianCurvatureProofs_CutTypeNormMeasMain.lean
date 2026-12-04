-- Prove2me | Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:20.627168+00:00
-- url     : https://prove2.me/theorems/6f4d34ca-9935-5326-baed-a73ca90bfcb7
-- title:
--   Cut Type Norm Meas Main
-- statement:
--   Definitions and structural lemmas for Cut Type Norm Meas Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasMain.lean

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_add
import Theorems.hex_84.hex_eb.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_smul
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_60.hex_63.Thm_Formalism_FourierDecayAlt_P_PBM_prW_smul
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section aux
variable {k r : ℕ}
def prWL (z : Fin (2 * r + k + 1) → ℂ) : (Fin (2 * r + k + 1) → ℂ) →ₗ[ℂ] (Fin (2 * r + k + 1) → ℂ) where
  toFun := D.prW k r z
  map_add' := Formalism.FourierDecayAlt.P.Dx2.DF.prW_add z
  map_smul' c v := Formalism.FourierDecayAlt.P.Dx2.DF.prW_smul z v c
end aux
section main
end main
end
end Formalism.FourierDecayAlt.P.CutBP.TNM


