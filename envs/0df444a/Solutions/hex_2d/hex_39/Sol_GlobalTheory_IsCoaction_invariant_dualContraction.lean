-- Prove2me | solution 1 for GlobalTheory.IsCoaction.invariant_dualContraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:56.865845+00:00
-- url     : https://prove2.me/submissions/09d92b53-7833-402d-a5ef-4737665edf03

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_IsCoaction_invariant_iff_forall_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R H M : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [AddCommGroup M] [Module R M]
namespace GlobalTheory
namespace IsCoaction
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] H} (h : IsCoaction ρ)
    {Λ : CartierDual R H} (hΛ : ∀ w ∈ RingHom.ker (counitAlgHom R (CartierDual R H)), w * Λ = 0)
    (m : M) : ρ (dualContraction ρ Λ m) = dualContraction ρ Λ m ⊗ₜ 1 :=
  h.invariant_iff_forall_ker.2 fun w hw => by
    rw [← Module.End.mul_apply, ← h.dualContraction_mul, hΛ w hw, map_zero, LinearMap.zero_apply]
end IsCoaction
end GlobalTheory
