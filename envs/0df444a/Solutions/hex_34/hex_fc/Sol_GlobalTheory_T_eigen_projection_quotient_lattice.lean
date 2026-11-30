-- Prove2me | solution 1 for GlobalTheory.T.eigen_projection_quotient_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:41.735798+00:00
-- url     : https://prove2.me/submissions/e912c797-3f86-4646-bbb8-bf92bffbf963

import Mathlib
import Definitions.hex_04.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLatticeStatement
import Theorems.hex_d2.hex_41.Thm_GlobalTheory_eig_projection_quotLattice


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
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → ∃ π : (Fin h → C) →ₗ[C] eig C ρ τ, (∀ x : eig C ρ τ, π x = x) ∧ (∀ (z : Fin h → C) (x : eig C ρ τ), (z - (x : Fin h → C) ∈ ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ σ.1) ↔ x = π z) ∧ quotLattice C ρ τ = Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) := by
  first | exact @GlobalTheory.eig_projection_quotLattice | exact GlobalTheory.eig_projection_quotLattice | (intros; apply GlobalTheory.eig_projection_quotLattice <;> assumption)
end _root_.GlobalTheory.T
