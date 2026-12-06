-- Prove2me | solution 1 for GlobalTheory.NL.EvdR.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:43.573565+00:00
-- url     : https://prove2.me/submissions/edd14fed-ba39-4c4d-83d3-d0e42ff306b3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_a8.hex_91.Thm_GlobalTheory_NL_EvdR_dvd_part_sub
import Theorems.hex_13.hex_a6.Thm_GlobalTheory_NL_EvdR_eq_zero_of_dvd
import Theorems.hex_71.hex_bc.Thm_GlobalTheory_NL_EvdR_exists_lim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.EvdR
variable {L A : Type*} [Field L] [CommRing A] (c : L →+* A) (t : A)
variable [IsAdicComplete (Ideal.span {t}) A]
theorem solution : ∃ ev : PowerSeries L →+* A, ∀ f M, t ^ M ∣ ev f - part c t M f := by
  choose e he using exists_lim c t
  have key : ∀ f x, (∀ M, t ^ M ∣ x - part c t M f) → e f = x := fun f x h => by
    refine sub_eq_zero.1 (eq_zero_of_dvd t _ fun n => ?_)
    have := dvd_sub (he f n) (h n)
    rwa [sub_sub_sub_cancel_right] at this
  refine ⟨⟨⟨⟨e, key _ _ fun M => ?_⟩, fun f g => key _ _ fun M => ?_⟩, key _ _ fun M => ?_,
    fun f g => key _ _ fun M => ?_⟩, he⟩
  · have := dvd_part_sub c t M 1 1 fun k _ => by
      rw [PowerSeries.coeff_one, Polynomial.coeff_one]
    rw [map_one] at this
    exact dvd_sub_comm.1 this
  · have h := dvd_part_sub c t M (f * g) (PowerSeries.trunc M f * PowerSeries.trunc M g) fun k hk => by
      rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
    rw [map_mul] at h
    have h' := dvd_sub (dvd_add ((he f M).mul_right (e g)) ((he g M).mul_left (part c t M f))) h
    convert h' using 1
    simp only [part]
    ring
  · simp [part]
  · have h' := dvd_add (he f M) (he g M)
    convert h' using 1
    simp only [part, map_add]
    ring
