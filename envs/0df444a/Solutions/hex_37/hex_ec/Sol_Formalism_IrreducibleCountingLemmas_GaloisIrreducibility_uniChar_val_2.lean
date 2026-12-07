-- Prove2me | solution 2 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.uniChar_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:16.989437+00:00
-- url     : https://prove2.me/submissions/b04350c7-f5b5-4d4a-815f-d6eeb3e051dd

import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_97.hex_27.Def_Lemmata_TwistedIdempotents_TwistedIdem
import Definitions.hex_ec.hex_24.Def_Formalism_PadicSubsetSums_StableGradedCounts_MemBesselSetZeroIffUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
variable {K : Type} [Field K] {N : ℕ}
theorem solution (ψ₀ : AddChar K ℂ) (u : uniSub K N) :
    ((uniChar ψ₀ N u : ℂˣ) : ℂ) = ψ₀ (edgeSum ((u : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)) := by 
  rfl
