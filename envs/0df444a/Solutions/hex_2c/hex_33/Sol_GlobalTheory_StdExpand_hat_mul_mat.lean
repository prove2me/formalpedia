-- Prove2me | solution 1 for GlobalTheory.StdExpand.hat_mul_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:50.601752+00:00
-- url     : https://prove2.me/submissions/f4bf2491-3eb8-4f65-8566-d0f42ec727c5

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralTensorSwapIffMemIdealSubgroupStatement
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharIndicatorMulIntegralFrameStatement
import Definitions.hex_b0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberIntegralFrameEqStatement
import Definitions.hex_dd.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharIndicatorEqOneOfCongruentOneStatement
import Definitions.hex_72.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryLiftIdempotentPartStatement
import Definitions.hex_63.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstConjEqSumCosetIndicators
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_bc.hex_ce.Thm_Formalism_L2_Th1_Top_CalcPAux_sum_mem
import Theorems.hex_7b.hex_f2.Thm_GlobalTheory_CongApprox_mul_mem_hatId
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_FunObj_StdDatum_mul_mem_hatId
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
noncomputable section
open GlobalTheory GlobalTheory.StdExpand
open GlobalTheory.BotClassDict (finQ)
open GlobalTheory.StdRead.CharVal
variable {D : D7}
local notation "𝔸" => Formalism.MainNotions.StandardLatticesGL3.AE
namespace GlobalTheory.StdExpand
theorem _root_.solution {𝔪 : Ideal (𝓞 D.host.E)} {a : ℕ} {A B : Matrix (Fin a) (Fin a) (𝔸 D)} (hA : ∀ i j, A i j ∈ hatId D 𝔪)
    (hB : ∀ i j, B i j ∈ OhE D) (i j : Fin a) : (A * B) i j ∈ hatId D 𝔪 := by
  rw [Matrix.mul_apply]
  refine sum_mem fun l _ => ?_
  rw [mul_comm]
  exact GlobalTheory.FunObj.StdDatum.mul_mem_hatId (hB l j) (hA i l)
end GlobalTheory.StdExpand
