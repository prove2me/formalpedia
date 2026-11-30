-- Prove2me | solution 1 for PI.TwChrOne.Pf.twChrOne_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:21:41.320928+00:00
-- url     : https://prove2.me/submissions/1254daa7-29cb-46ee-a917-9c19806f9bfc

import Definitions.hex_c2.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_IsIntegralAtSuperdiagonalSum
import Definitions.hex_c6.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_TwChrOneMain
import Theorems.hex_54.hex_07.Thm_PI_TwChrOne_Pf_Mb_mul_of
import Theorems.hex_a0.hex_57.Thm_PI_TwChrOne_Pf_hI_of
import Theorems.hex_76.hex_05.Thm_PI_TwChrOne_Pf_inX_eN
import Theorems.hex_5e.hex_d7.Thm_PI_TwChrOne_Pf_isIntegralAt_superdiagonalSum
import Theorems.hex_e4.hex_0e.Thm_PI_TwChrOne_Pf_isUnit_Mb
import Theorems.hex_10.hex_66.Thm_PI_TwChrOne_Pf_redP_det_Ment
import Theorems.hex_69.hex_b2.Thm_PI_TwChrOne_Pf_red_DA
import Theorems.hex_1b.hex_24.Thm_PI_TwChrOne_Pf_unitV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwChrOne PI.TwChrOne.Pf
namespace PI.TwChrOne.Pf
theorem _root_.solution : PI.TwChrOne.TwChrOne := by
  intro E K _ _ _ _ P psi ξ kj N c hpsi

  have memJ : ∀ r ∈ Loc.Cbe (LocE.JQ P (Ideal.absNorm P.asIdeal) kj N c)
      (1 : Sp E (N + c) ≃ₗ[E] Sp E (N + c)), r ∈ LocE.JQ P (Ideal.absNorm P.asIdeal) kj N c := by
    intro r hr
    unfold Loc.Cbe at hr
    have h2 := (Subgroup.mem_inf.mp hr).2
    rw [Subgroup.mem_comap] at h2
    simpa using h2

  have chi_eq : ∀ r ∈ LocE.JQ P (Ideal.absNorm P.asIdeal) kj N c,
      ChiL P psi ξ kj N c 1 r = (LocE.unitV ξ (Ment kj N c r).det)⁻¹ := by
    intro r hr
    unfold ChiL
    rw [hpsi _ (isIntegralAt_superdiagonalSum P (hI_of P hr)), inv_one, one_mul, inv_one, one_mul, mul_one]
    rfl
  have unit_of : ∀ r ∈ LocE.JQ P (Ideal.absNorm P.asIdeal) kj N c,
      IsUnit (redP P (Ment kj N c r).det) := by
    intro r hr
    rw [redP_det_Ment P (hI_of P hr)]
    exact isUnit_Mb P hr
  refine ⟨fun r hr => ?_, fun r hr r' hr' r'' hr'' hx => ?_⟩
  · have hJ := memJ r hr
    rw [chi_eq r hJ]
    refine inv_ne_zero ?_
    unfold LocE.unitV
    rw [dif_pos (unit_of r hJ)]
    exact Units.ne_zero _
  · have hJ := memJ r hr
    have hJ' := memJ r' hr'
    have hJ'' := memJ r'' hr''
    rw [chi_eq r hJ, chi_eq r' hJ', chi_eq r'' hJ'', ← mul_inv]
    congr 1
    apply unitV_mul P ξ (unit_of r hJ) (unit_of r' hJ')
    rw [redP_det_Ment P (hI_of P hJ''), redP_det_Ment P (hI_of P hJ), redP_det_Ment P (hI_of P hJ'),
      ← Matrix.det_mul]
    congr 1
    apply Mb_mul_of P (fun i hi1 hi2 j hj => red_DA P hJ i hi1 hi2 j hj) (hI_of P hJ) (hI_of P hJ')
    intro t
    have ht : kj + t.1 < N := by have := t.isLt; omega
    have := hx (Loc.eN E N (kj + t.1))
    rwa [inX_eN ht] at this
end PI.TwChrOne.Pf
