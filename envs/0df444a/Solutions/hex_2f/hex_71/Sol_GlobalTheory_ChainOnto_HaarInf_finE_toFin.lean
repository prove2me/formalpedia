-- Prove2me | solution 1 for GlobalTheory.ChainOnto.HaarInf.finE_toFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:10.621343+00:00
-- url     : https://prove2.me/submissions/46f09126-7ffb-4c62-a334-e6a9f2d08698

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MapRestrictIsHaarOfOpenProductCompactStatement
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactFiniteAdelicSubgroupIntegralOpenStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevel
import Theorems.hex_22.hex_11.Thm_GlobalTheory_ChainOnto_HaarInf_finE_of_mem_ginfC
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.HaarInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChainOnto.HaarInf
theorem _root_.solution (V : HSp D) (g : GA D V) : Lev.finE V (GlobalTheory.AutMult.toFin V g : GA D V) = Lev.finE V g := by
  conv_rhs => rw [← GlobalTheory.AutMult.toInf_mul_toFin g]
  rw [map_mul, finE_of_mem_ginfC V (GlobalTheory.AutMult.toInf V g).2, one_mul]
end GlobalTheory.ChainOnto.HaarInf
