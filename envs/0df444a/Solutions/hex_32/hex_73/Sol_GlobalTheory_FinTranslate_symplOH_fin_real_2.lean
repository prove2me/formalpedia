-- Prove2me | solution 2 for GlobalTheory.FinTranslate.symplOH_fin_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:11.405152+00:00
-- url     : https://prove2.me/submissions/54aedbe4-68a9-46b6-8b1f-5a030bccd5cb

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Theorems.hex_34.hex_72.Thm_GlobalTheory_FinTranslate_symplOH_smul_left
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_FinTranslate_symplOH_smul_right
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_FinTranslate_symplOH_zero_left
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_FinTranslate_smul_fin
import Theorems.hex_06.hex_11.Thm_GlobalTheory_FinTranslate_smul_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
variable {S T}
namespace GlobalTheory.FinTranslate
theorem _root_.solution {u v : WO S T} (hu : u.map (infPart D) = 0) (hv : v.map (finPart D) = 0) :
    symplOH S T u v = 0 := by
  rw [← smul_real hv, symplOH_smul_right, ← symplOH_smul_left, smul_fin hu, symplOH_zero_left]
end GlobalTheory.FinTranslate
