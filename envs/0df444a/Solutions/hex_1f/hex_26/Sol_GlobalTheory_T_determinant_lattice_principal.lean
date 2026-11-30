-- Prove2me | solution 1 for GlobalTheory.T.determinant_lattice_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:27.027907+00:00
-- url     : https://prove2.me/submissions/7ff05379-31a9-4cca-b7d0-4443243a8ebb

import Mathlib
import Definitions.hex_0f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLatticePrincipal
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ba.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLatticePrincipalStatement
import Theorems.hex_d8.hex_c1.Thm_GlobalTheory_detLattice_eq_span_singleton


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
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ), v.Integers O → ∀ (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → Module.finrank C (eig C ρ τ) = N → Module.finrank C (detLine C ρ τ N) = 1 ∧ ∃ w : detLine C ρ τ N, w ≠ 0 ∧ detLattice C ρ τ N = Submodule.span O {w} := by
  first | exact @GlobalTheory.detLattice_eq_span_singleton | exact GlobalTheory.detLattice_eq_span_singleton | (intros; apply GlobalTheory.detLattice_eq_span_singleton <;> assumption)
end _root_.GlobalTheory.T
