-- Prove2me | solution 1 for GlobalTheory.AdmClasses.not_isUnit_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:23.333257+00:00
-- url     : https://prove2.me/submissions/17025908-5ba9-457e-b340-579588cfcffa

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
namespace GlobalTheory.AdmClasses
theorem _root_.solution (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
    [Algebra.IsIntegral ℤ_[l] O] (hi : Function.Injective (algebraMap ℤ_[l] O)) : ¬ IsUnit ((l : ℕ) : O) := by
  intro hu
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O)
    (IsLocalRing.maximalIdeal ℤ_[l]) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hmem : ((l : ℕ) : ℤ_[l]) ∈ Q.comap (algebraMap ℤ_[l] O) := by
    rw [hQc]
    exact (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.p_nonunit
  rw [Ideal.mem_comap, map_natCast] at hmem
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
end GlobalTheory.AdmClasses
