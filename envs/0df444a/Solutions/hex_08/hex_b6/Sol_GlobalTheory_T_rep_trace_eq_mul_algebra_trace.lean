-- Prove2me | solution 1 for GlobalTheory.T.rep_trace_eq_mul_algebra_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:00:39.049402+00:00
-- url     : https://prove2.me/submissions/d7a0ae12-4146-4550-982c-b96d1fe74853

import Mathlib
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_87.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceStatement
import Theorems.hex_51.hex_bc.Thm_GlobalTheory_traceOnLattice_eq_rank_mul_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (ρ : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) ℤ_[p]) (a : Λ), (ρ a).trace = (N : ℤ_[p]) * Algebra.trace ℤ_[p] Λ a := by
  first | exact @GlobalTheory.traceOnLattice_eq_rank_mul_trace | exact GlobalTheory.traceOnLattice_eq_rank_mul_trace | (intros; apply GlobalTheory.traceOnLattice_eq_rank_mul_trace <;> assumption)
end _root_.GlobalTheory.T
