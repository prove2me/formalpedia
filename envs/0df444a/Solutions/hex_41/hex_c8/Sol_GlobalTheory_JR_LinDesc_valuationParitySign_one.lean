-- Prove2me | solution 1 for GlobalTheory.JR.LinDesc.valuationParitySign_one
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:37:25.770996+00:00
-- url     : https://prove2.me/submissions/599d470a-ab8c-4f4d-a4df-b7c54b82b4fd

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_6b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasureStatement
import Definitions.hex_af.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralLinearHaarIsMulRightInvariantUnramifiedStatement
import Definitions.hex_ad.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedValuationParitySignCharacterKernelNormStatement
import Definitions.hex_5a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegrandIsLocallyConstantCoStatement
import Definitions.hex_88.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisInvKRegularIffIsUnitStatement
import Definitions.hex_44.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisBorderedMatrixNormalFormInvariants
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FubiniCutoffIntegralGeneralLinearTorusStatement
import Definitions.hex_3d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrbitalIntegralLinearDescentCutoff
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.LinDesc

theorem solution {F : Type} [NormedField F] : eta (1 : F) = 1 := by
  unfold GlobalTheory.JR.eta
  rw [if_pos ⟨1, by simp⟩]
