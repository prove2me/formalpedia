-- Prove2me | solution 1 for GlobalTheory.SemilinTransport.onFactor_rep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:56.087845+00:00
-- url     : https://prove2.me/submissions/1be54b57-f4ac-4f0b-b3b5-405f19f91c98

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_60.hex_37.Thm_Formalism_UG_dualWeylRep_apply
import Theorems.hex_3e.hex_27.Thm_GlobalTheory_SemilinTransport_fix_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)
theorem solution (g : R ≃+* R) (u : GL (Fin N) R)
    (hu : ∀ a b, g ((u : Matrix (Fin N) (Fin N) R) a b) = (u : Matrix (Fin N) (Fin N) R) a b) (ν : Fin N → ℕ)
    (f : Formalism.GradedWeylDivisibility.dualWeyl R N N ν) :
    onFactor (g : R →+* R) N N ν (Formalism.UG.dualWeylRep R N N ν u f) =
      Formalism.UG.dualWeylRep R N N ν u (onFactor (g : R →+* R) N N ν f) := by
  ext1
  simp only [onFactor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Formalism.UG.dualWeylRep_apply]
  unfold Formalism.UG.dwAct Formalism.GradedWeylDivisibility.rowAct
  rw [aeval_eq_bind₁, map_bind₁]
  congr 2
  funext v
  simp only [map_sum, map_mul, map_C, map_X]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := fix_inv N g u hu v.1 b
  simp only [RingHom.coe_coe] at this ⊢
  rw [this]
