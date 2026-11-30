-- Prove2me | solution 1 for GlobalTheory.NormalDescent.mem_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:06:52.710049+00:00
-- url     : https://prove2.me/submissions/b72bac04-2f61-42b0-90e3-6b057bfcd50f

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.NormalDescent
theorem _root_.solution {R : Type} [CommRing R] [Algebra A R] (P : Ideal R) [hP : P.IsPrime] (g : A[X])
    (hg : g.Monic) (hc : ∀ i < g.natDegree, algebraMap A R (g.coeff i) ∈ P) (w : R) (hw : aeval w g = 0) :
    w ∈ P := by
  have key := hw
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hg.coeff_natDegree, one_smul] at key
  have hsum : (∑ i ∈ Finset.range g.natDegree, g.coeff i • w ^ i) ∈ P := by
    refine P.sum_mem fun i hi => ?_
    rw [Algebra.smul_def]
    exact P.mul_mem_right _ (hc i (Finset.mem_range.mp hi))
  have hpow : w ^ g.natDegree ∈ P := by
    have e : w ^ g.natDegree = -(∑ i ∈ Finset.range g.natDegree, g.coeff i • w ^ i) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact key
    rw [e]
    exact P.neg_mem hsum
  exact hP.mem_of_pow_mem _ hpow
end GlobalTheory.NormalDescent
