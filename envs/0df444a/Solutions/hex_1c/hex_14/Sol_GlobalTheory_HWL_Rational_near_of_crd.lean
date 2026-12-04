-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.near_of_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:45:06.434176+00:00
-- url     : https://prove2.me/submissions/13a4cb3e-5608-4f66-a51e-e00a2b9105a1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_Decompl_coeff_inclW
import Theorems.hex_9b.hex_a8.Thm_GlobalTheory_Decompl_coeff_zero_piW
import Theorems.hex_0c.hex_5c.Thm_GlobalTheory_Decompl_crd_mul
import Theorems.hex_83.hex_30.Thm_GlobalTheory_Decompl_crd_sum
import Theorems.hex_08.hex_3c.Thm_GlobalTheory_Decompl_nearPi_iff_crd
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_Decompl_piR_eq
import Theorems.hex_ee.hex_29.Thm_GlobalTheory_Decompl_sub_coeff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (y : RW LL) (N m : ℕ) (w : Fin (Module.finrank ℤ_[l] ↥(OL LL)) → Loc.Ainf l)
    (v : Fin (Module.finrank ℤ_[l] ↥(OL LL)) → OCb l)
    (h : ∀ i, algebraMap (OCb l) (Cb l) ((AI.εroot s - 1) ^ N) * (crd (basisO LL) i y).coeff 0 =
      algebraMap (OCb l) (Cb l) ((w i).coeff 0 + (AI.εroot s - 1) ^ (N + m) * v i)) :
    NearPi AI LL s (N + m) (piR AI LL s ^ N * y - ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] inclW l (w i)) := by
  refine (nearPi_iff_crd AI LL s _ _).2 fun i => ⟨v i, ?_⟩
  have h1 : piR AI LL s ^ N = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (inclW l (piW AI s) ^ N) := by
    rw [piR_eq, Algebra.TensorProduct.tmul_pow, one_pow]
  have h4 : (inclW l (piW AI s) ^ N).coeff 0 = (inclW l (piW AI s)).coeff 0 ^ N :=
    map_pow (WittVector.constantCoeff : WCb l →+* Cb l) _ _
  rw [LinearMap.map_sub, sub_coeff_zero, h1, crd_mul, crd_sum, WittVector.mul_coeff_zero, h4,
    coeff_zero_piW, coeff_inclW]
  have h5 := h i
  rw [map_add, map_pow] at h5
  exact sub_eq_of_eq_add' h5
end GlobalTheory.HWL.Rational
