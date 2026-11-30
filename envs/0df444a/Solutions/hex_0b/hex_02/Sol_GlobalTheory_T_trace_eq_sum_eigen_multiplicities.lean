-- Prove2me | solution 1 for GlobalTheory.T.trace_eq_sum_eigen_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:09.032142+00:00
-- url     : https://prove2.me/submissions/20b6ebae-9143-4c4a-ac18-9a3cd17c0703

import Mathlib
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicities
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicitiesStatement
import Theorems.hex_82.hex_52.Thm_GlobalTheory_trace_eq_sum_eigenspaces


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
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → {σ : Λ →+* O | eig C ρ σ ≠ ⊥}.Finite ∧ ∀ S : Finset (Λ →+* O), (∀ σ, eig C ρ σ ≠ ⊥ → σ ∈ S) → ∀ a : Λ, algebraMap O C (ρ a).trace = ∑ σ ∈ S, (Module.finrank C (eig C ρ σ) : C) * algebraMap O C (σ a) := by
  first | exact @GlobalTheory.trace_eq_sum_eigenspaces | exact GlobalTheory.trace_eq_sum_eigenspaces | (intros; apply GlobalTheory.trace_eq_sum_eigenspaces <;> assumption)
end _root_.GlobalTheory.T
