-- Prove2me | solution 1 for GlobalTheory.WeilContF.realCh_realCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:02.794816+00:00
-- url     : https://prove2.me/submissions/2e141b19-6d02-4eaf-9181-75fc6cbd2a5b

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
import Theorems.hex_7c.hex_94.Thm_GlobalTheory_WeilContF_pair_fst_eInf_mul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF
open scoped Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finiteFE _root_.GlobalTheory.WeilContF.modTop topRing
namespace GlobalTheory.WeilContF
theorem _root_.solution (nS nT : ℕ) (y : WOF F E nS nT) :
    realCh F E nS nT (realCo F E nS nT (eInf F • y)) = eInf F • y := by
  funext i j
  show (crd F E).symm (fun l => pairA F ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    (InfiniteAdeleRing.ringEquiv_mixedSpace F ((crd F E ((eInf F • y) i j)) l).1)) 0) = (eInf F • y) i j
  have e : (eInf F • y) i j = eInf F • y i j := rfl
  rw [e, LinearEquiv.map_smul]
  conv_rhs => rw [← (crd F E).symm_apply_apply (eInf F • y i j), LinearEquiv.map_smul]
  congr 1
  funext l
  rw [RingEquiv.symm_apply_apply]
  exact pair_fst_eInf_mul _
end GlobalTheory.WeilContF
