-- Prove2me | solution 1 for GlobalTheory.RSnm.inS_colGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:49:13.314488+00:00
-- url     : https://prove2.me/submissions/ac9bb4a9-54d3-4dfa-b5d7-c67b9a4359ec

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_5f.hex_f7.Thm_GlobalTheory_RSnm_mul_apply_of_row
import Theorems.hex_f0.hex_2f.Thm_GlobalTheory_RSnm_mul_apply_of_col
import Theorems.hex_31.hex_95.Thm_GlobalTheory_RSnm_colGL_row_last
import Theorems.hex_01.hex_89.Thm_GlobalTheory_RSnm_colGL_col
import Theorems.hex_e4.hex_1c.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mul_apply_of_col
import Theorems.hex_61.hex_fb.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mul_apply_of_row
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_ba.hex_b5.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_6b.hex_1d.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_apply
import Theorems.hex_6b.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_colGL
import Theorems.hex_19.hex_86.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_partialCoeff
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL



set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GroundTheory.Automorphic.FourierWhittaker (colGL uMat uMat_apply colX colX_apply coe_uGL blockGL blockMat blockMat_apply
  coe_blockGL partialCoeff stepCoeff vecCoeff vecDomain vecMeasure det_uMat)
open GlobalTheory GlobalTheory.RSnm
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff_self partialCoeff_of_lt continuous_partialCoeff continuous_colGL
  vecMeasure_vecDomain measurableSet_vecDomain)
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a n m : ℕ}
namespace GlobalTheory.RSnm
theorem _root_.solution {k : ℕ} (hk : k ≠ m) (y : Fin k → Ad E) {g : GA E n} (hg : InS m g) :
    InS m (colGL (n := n) k y * g) := by
  refine ⟨fun j t hj => ?_, fun i l hl => ?_⟩
  · rw [Units.val_mul, mul_apply_of_row (fun t => colGL_row_last k y hj t)]
    exact hg.1 j t hj
  · rw [Units.val_mul, mul_apply_of_col (fun t => hg.2 t l hl)]
    exact colGL_col hk y hl i
end GlobalTheory.RSnm
