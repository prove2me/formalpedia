-- Prove2me | solution 1 for GlobalTheory.CxForm.opAt_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:58:41.078186+00:00
-- url     : https://prove2.me/submissions/11e55136-bde4-43fb-9b8f-edd62b7c04cc

import Mathlib
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbar
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b6.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CupPair
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Theorems.hex_60.hex_00.Thm_GlobalTheory_CxForm_dirD_comm
import Theorems.hex_ae.hex_81.Thm_GlobalTheory_CxForm_opAt_opAt
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_88.hex_0b.Thm_GlobalTheory_CxForm_FormMul_repr_coefwise
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.GoodMetric (coordVec)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ} {v : V n}
namespace GlobalTheory.CxForm
theorem _root_.solution (s t : Fin n → Fin n ⊕ Fin n) {F : V n → Alt n}
    (hF : ∀ S, ContDiffAt ℝ 2 (fun x => (bas n).repr (F x) S) v) :
    opAt s (opAt t F) v + opAt t (opAt s F) v = 0 := by
  rw [opAt_opAt s t hF, opAt_opAt t s hF, Finset.sum_comm (f := fun a b =>
    ExteriorAlgebra.ι ℂ (Pi.single (t a) 1) * _ * _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : coefwise (fun f => dirD (t b) (dirD (s a) f) v) F = coefwise (fun f => dirD (s a) (dirD (t b) f) v) F :=
    (bas n).ext_elem fun S => by rw [FormMul.repr_coefwise, FormMul.repr_coefwise, dirD_comm (hF S)]
  rw [this, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
end GlobalTheory.CxForm
