-- Prove2me | solution 1 for GlobalTheory.IsCoaction.invariant_iff_forall_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:48:42.269173+00:00
-- url     : https://prove2.me/submissions/1deafe26-8de6-451c-927d-cbd4da80f632

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_39.hex_7e.Thm_GlobalTheory_IsCoaction_dualModule_isScalarTower
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_forall_ker_smul_eq_zero_iff
import Theorems.hex_6f.hex_c0.Thm_GlobalTheory_invariant_iff_dualContraction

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
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] H} (h : IsCoaction ρ) {m : M} :
    ρ m = m ⊗ₜ 1 ↔
      ∀ w ∈ RingHom.ker (counitAlgHom R (CartierDual R H)), dualContraction ρ w m = 0 :=
  letI := h.dualModule
  haveI := h.dualModule_isScalarTower
  invariant_iff_dualContraction.trans
    (forall_ker_smul_eq_zero_iff (counitAlgHom R (CartierDual R H)) m).symm
end IsCoaction
end GlobalTheory
