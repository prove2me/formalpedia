-- Prove2me | solution 1 for GlobalTheory.ChainOnto.HaarInf.proj_of_mem_ginfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:23.468781+00:00
-- url     : https://prove2.me/submissions/3baa655e-f4e7-4a55-98f4-0a82068729f9

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MapRestrictIsHaarOfOpenProductCompactStatement
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactFiniteAdelicSubgroupIntegralOpenStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevel
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AutMult.toInf_coe



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.HaarInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChainOnto.HaarInf
theorem _root_.solution (V : HSp D) (x : GinfC V) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v (x : GA D V) = 1 := by
  rw [← GlobalTheory.AutMult.toInf_coe x]
  exact GlobalTheory.AdelicU.proj_ofInf _ _ v _
end GlobalTheory.ChainOnto.HaarInf
