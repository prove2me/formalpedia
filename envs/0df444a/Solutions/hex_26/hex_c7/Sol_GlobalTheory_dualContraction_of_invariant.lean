-- Prove2me | solution 1 for GlobalTheory.dualContraction_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:26.339068+00:00
-- url     : https://prove2.me/submissions/7d6fd8c3-2a65-4b76-a8aa-db31be1acccb

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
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
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] H} {m : M} (hm : ρ m = m ⊗ₜ 1)
    (Λ : CartierDual R H) : dualContraction ρ Λ m = Λ 1 • m :=
  invariant_iff_dualContraction.1 hm Λ
end GlobalTheory
