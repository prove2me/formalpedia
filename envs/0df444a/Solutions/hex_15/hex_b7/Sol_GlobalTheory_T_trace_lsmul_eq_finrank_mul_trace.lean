-- Prove2me | solution 1 for GlobalTheory.T.trace_lsmul_eq_finrank_mul_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:13.782647+00:00
-- url     : https://prove2.me/submissions/0805ad28-17a2-46b0-92d6-63267e9f570e

import Mathlib
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLsmulEqFinrankMulTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLsmulEqFinrankMulTraceStatement
import Theorems.hex_35.hex_c1.Thm_GlobalTheory_trace_lsmul_free_eq_finrank_mul_trace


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
theorem _root_.solution : ∀ (R Λ M : Type) [CommRing R] [Nontrivial R] [CommRing Λ] [Nontrivial Λ] [Algebra R Λ] [Module.Free R Λ] [Module.Finite R Λ] [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M] [Module.Free Λ M] [Module.Finite Λ M] (a : Λ), LinearMap.trace R M (Algebra.lsmul R R M a) = (Module.finrank Λ M : R) * Algebra.trace R Λ a := by
  first | exact @GlobalTheory.trace_lsmul_free_eq_finrank_mul_trace | exact GlobalTheory.trace_lsmul_free_eq_finrank_mul_trace | (intros; apply GlobalTheory.trace_lsmul_free_eq_finrank_mul_trace <;> assumption)
end _root_.GlobalTheory.T
