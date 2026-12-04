-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.eq_one_of_finPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:51.849701+00:00
-- url     : https://prove2.me/submissions/a883980d-b42a-4f8c-ad5d-e0e209998289

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_d9.hex_c3.Thm_GlobalTheory_ClassRegroup_finG_finPt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_23.hex_87.Thm_GlobalTheory_DefFree_AdelCls_adelic_classes
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
namespace GlobalTheory.ClassRegroup
theorem _root_.solution (V : HSp D) {γ : GA D V} (hγ : γ ∈ GQ V) (h : finPt V γ = 1) : γ = 1 := by
  refine (GlobalTheory.DefFree.AdelCls.adelic_classes D V).2.2.2.1 γ hγ (Subtype.ext ?_)
  have := congrArg (finG V) h
  rw [finG_finPt, map_one] at this
  exact this
end GlobalTheory.ClassRegroup
