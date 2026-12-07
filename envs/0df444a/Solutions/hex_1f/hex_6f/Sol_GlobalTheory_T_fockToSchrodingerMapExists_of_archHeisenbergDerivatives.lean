-- Prove2me | solution 1 for GlobalTheory.T.fockToSchrodingerMapExists_of_archHeisenbergDerivatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:07.562773+00:00
-- url     : https://prove2.me/submissions/55a5bb30-bf58-48c7-a11d-849baf4ff334

import Mathlib
import Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDeriva
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f6.hex_d6.Thm_GlobalTheory_FockMapEx_fockEx_of_derEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.FockEx := by
  first | exact @GlobalTheory.FockMapEx.fockEx_of_derEx | exact GlobalTheory.FockMapEx.fockEx_of_derEx | (intros; apply GlobalTheory.FockMapEx.fockEx_of_derEx <;> assumption)
end _root_.GlobalTheory.T
