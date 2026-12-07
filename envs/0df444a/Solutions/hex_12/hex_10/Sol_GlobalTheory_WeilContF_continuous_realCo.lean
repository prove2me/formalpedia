-- Prove2me | solution 1 for GlobalTheory.WeilContF.continuous_realCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:29:18.112046+00:00
-- url     : https://prove2.me/submissions/479c126c-54a8-4198-8848-306df14117f3

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
import Theorems.hex_37.hex_fa.Thm_GlobalTheory_WeilContF_continuous_mixed
import Theorems.hex_ea.hex_38.Thm_GlobalTheory_WeilContF_continuous_crd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
theorem _root_.solution (nS nT : ℕ) : Continuous (realCo F E nS nT) := by
  refine continuous_pi fun p => ?_
  exact (continuous_mixed F).comp (continuous_fst.comp ((continuous_apply p.2.2).comp
    (continuous_crd.comp ((continuous_apply p.2.1).comp (continuous_apply p.1)))))
end GlobalTheory.WeilContF
