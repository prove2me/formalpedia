-- Prove2me | Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:37.749173+00:00
-- url     : https://prove2.me/theorems/1a93f948-d4bf-5893-9ae4-5cfe90dd4180
-- title:
--   Heat Kernel Fundamental Domain Pull
-- statement:
--   Definitions and structural lemmas for Heat Kernel Fundamental Domain Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSectionsStatement
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.OneVec
namespace HeatPull
theorem pullOp_apply {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (w : Ext (1 + 1 + g)) :
    pullOp a K w = ∑ S : Finset (Fin (1 + 1)), lamL S (pullFullL a (K (rhoL S w))) := by
  simp [pullOp, ContinuousLinearMap.sum_apply]
theorem pullOp_add {n g : ℕ} (a : Fin n → ℂ) (K K' : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    pullOp a (K + K') = pullOp a K + pullOp a K' := by
  ext1 w
  simp [pullOp_apply, Finset.sum_add_distrib]
theorem pullOp_smul {n g : ℕ} (a : Fin n → ℂ) (c : ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    pullOp a (c • K) = c • pullOp a K := by
  ext1 w
  simp [pullOp_apply, Finset.smul_sum]
def pullOpL {n g : ℕ} (a : Fin n → ℂ) :
    (Ext (n + n + g) →L[ℂ] Ext (n + n + g)) →L[ℂ] (Ext (1 + 1 + g) →L[ℂ] Ext (1 + 1 + g)) :=
  LinearMap.toContinuousLinearMap
    { toFun := pullOp a
      map_add' := pullOp_add a
      map_smul' := pullOp_smul a }
end HeatPull
open HeatPull
end GlobalTheory.TorsionForm.OneVec


