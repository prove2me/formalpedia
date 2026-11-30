-- Prove2me | solution 1 for GlobalTheory.IsCoaction.dualModule_isScalarTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:06:27.810463+00:00
-- url     : https://prove2.me/submissions/42be622c-29b1-47d6-b246-5afbc8df7e77

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer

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
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
variable [Coalgebra R C]
namespace GlobalTheory
namespace IsCoaction
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ) :
    letI := h.dualModule; IsScalarTower R (CartierDual R C) M :=
  letI := h.dualModule
  ⟨fun r w m => congr($((dualContraction ρ).map_smul r w) m)⟩
end IsCoaction
end GlobalTheory
