-- Prove2me | solution 1 for GlobalTheory.HWL.IoLayer.isUnit_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:45:08.653796+00:00
-- url     : https://prove2.me/submissions/8e431d83-e1bd-45e1-afa8-c9a6c59036b6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Theorems.hex_26.hex_23.Thm_GlobalTheory_Cyc_IoMap_constantCoeff_teich_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution (LL : FinExt l) (e : OCb l) (he : e ≠ 1) :
    IsUnit (inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l e - 1))) := by
  have h : IsUnit (inclW l (WittVector.teichmuller l e - 1)) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [inclW, WittVector.map_coeff, ← WittVector.constantCoeff_apply,
      GlobalTheory.Cyc.IoMap.constantCoeff_teich_sub]
    intro hz
    exact sub_ne_zero.2 he ((IsFractionRing.injective (OCb l) (Cb l)) (hz.trans (map_zero _).symm))
  exact h.map (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] RW LL)
end GlobalTheory.HWL.IoLayer
