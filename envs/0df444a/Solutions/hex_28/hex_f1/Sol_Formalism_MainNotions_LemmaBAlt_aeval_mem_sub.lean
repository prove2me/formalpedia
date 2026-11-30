-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.aeval_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:23.087181+00:00
-- url     : https://prove2.me/submissions/06be3bfe-4118-43f4-87cd-1e0992cf98d8

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_89.hex_8e.Thm_Formalism_MainNotions_LemmaBAlt_C_mem_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {τ : Type} (Sg : Subalgebra O (MvPolynomial τ (KK O))) (φ : σ → MvPolynomial τ (KK O))
    (hφ : ∀ v, φ v ∈ Sg) (F : MvPolynomial σ (KK O)) (hF : InA F) :
    (aeval φ : MvPolynomial σ (KK O) →ₐ[KK O] MvPolynomial τ (KK O)) F ∈ Sg := by
  classical
  rw [F.as_sum, map_sum]
  refine Subalgebra.sum_mem _ (fun m _ => ?_)
  rw [MvPolynomial.aeval_monomial]
  obtain ⟨c, hc⟩ := hF m
  rw [hc, MvPolynomial.algebraMap_eq]
  refine Subalgebra.mul_mem _ (C_mem_sub Sg c) ?_
  exact Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (hφ i) _)
end Formalism.MainNotions.LemmaBAlt
