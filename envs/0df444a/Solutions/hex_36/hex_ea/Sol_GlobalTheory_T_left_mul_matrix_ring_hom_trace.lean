-- Prove2me | solution 1 for GlobalTheory.T.left_mul_matrix_ring_hom_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:29.79518+00:00
-- url     : https://prove2.me/submissions/4913ff67-885f-45d6-a121-5e337aaad8f2

import Mathlib
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulMatrixRingHomTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulMatrixRingHomTraceStatement
import Theorems.hex_11.hex_e3.Thm_GlobalTheory_transposedRegularRep_ringHom_trace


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] (R Λ : Type) [CommRing R] [CommRing Λ] [Algebra R Λ] (n : ℕ) (b : Module.Basis (Fin n) R Λ) (φ : R →+* O), (∃ ρ : Λ →+* Matrix (Fin n) (Fin n) O, ⇑ρ = fun a : Λ => ((Algebra.leftMulMatrix b a).transpose).map φ) ∧ ∀ a : Λ, (((Algebra.leftMulMatrix b a).transpose).map φ).trace = φ (Algebra.trace R Λ a) := by
  first | exact @GlobalTheory.transposedRegularRep_ringHom_trace | exact GlobalTheory.transposedRegularRep_ringHom_trace | (intros; apply GlobalTheory.transposedRegularRep_ringHom_trace <;> assumption)
end _root_.GlobalTheory.T
