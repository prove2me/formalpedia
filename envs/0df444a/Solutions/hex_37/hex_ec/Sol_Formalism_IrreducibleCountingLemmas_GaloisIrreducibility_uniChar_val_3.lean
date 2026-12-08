-- Prove2me | solution 3 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.uniChar_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:08.881492+00:00
-- url     : https://prove2.me/submissions/c98b65ae-34a4-4cbe-b919-99d311d49525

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
