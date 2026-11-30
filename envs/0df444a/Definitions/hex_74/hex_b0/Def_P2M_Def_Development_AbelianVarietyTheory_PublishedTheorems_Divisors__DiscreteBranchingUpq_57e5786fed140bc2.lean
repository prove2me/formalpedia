-- Prove2me | Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:11:26.830474+00:00
-- url     : https://prove2.me/theorems/74b0c6de-aae5-4885-842e-68db14be0e3d
-- title:
--   Discrete Branching Upq
-- statement:
--   Definitions and structural lemmas for Discrete Branching Upq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteBranchingUpq.lean

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
namespace GlobalTheory.Published
open GlobalTheory.SepReal
def DiscreteBranchingUpq : Prop :=
  ∀ (n : ℕ) (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool),
    1 ≤ n → Signs e ε ε' → IsHCParam lam →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H')), IsDS ε lam π →
      (∀ mu : Fin n → ℝ, IsHCParam mu → IsDS ε' mu σ →
        (Interlaced ε lam ε' mu → ∃ j P, IsProj e ε' π σ j P) ∧
        (¬ Interlaced ε lam ε' mu → ∀ j, IsHMap e ε' π σ j → j = 0)) ∧
      (CompleteSpace H' → IsURepOn (UJset ε') σ → IsIrredOn (UJset ε') σ → (∃ j, IsHMap e ε' π σ j ∧ j ≠ 0) →
        ∃ (s : Equiv.Perm (Fin n)) (mu : Fin n → ℝ), IsHCParam mu ∧ Interlaced ε lam (ε' ∘ s) mu ∧
          IsDS (ε' ∘ s) mu (fun h => σ (h.submatrix s.symm s.symm)))
end GlobalTheory.Published


