-- Prove2me | Definitions.hex_12.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:09.544051+00:00
-- url     : https://prove2.me/theorems/126fc63b-0c34-5f6c-ae99-3f9a0db51b02
-- title:
--   Statements Blocks Lead Sandwich
-- statement:
--   Definitions and structural lemmas for Statements Blocks Lead Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsBlocksLeadSandwich.lean

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
open Classical in

def BlocksLeadSandwich.Statement : Prop :=
  ∀ (K L : Type) [Fintype K] [Fintype L] (n a₀ : ℕ) (f : (K → ℤ) → ℤ) (g : (K ⊕ L → ℤ) → ℤ)
    (p : MvPolynomial K ℚ) (p' : MvPolynomial (K ⊕ L) ℚ),
    p.totalDegree ≤ n → p'.totalDegree ≤ n →
    (∀ b : K → ℕ, (∀ k, a₀ ≤ b k) →
      (f (fun k => (b k : ℤ)) : ℚ) = MvPolynomial.eval (fun k => (b k : ℚ)) p) →
    (∀ b : K ⊕ L → ℕ, (∀ k, a₀ ≤ b k) →
      (g (fun k => (b k : ℤ)) : ℚ) = MvPolynomial.eval (fun k => (b k : ℚ)) p') →
    (∀ e : L → ℕ, ∃ c : ℕ, ∀ d δ : K → ℕ, (∀ k, c ≤ δ k) →
      f (fun k => (d k : ℤ)) ≤ g (Sum.elim (fun k => (d k : ℤ)) fun l => (e l : ℤ)) ∧
        g (Sum.elim (fun k => (d k : ℤ)) fun l => (e l : ℤ)) ≤ f (fun k => ((d k + δ k : ℕ) : ℤ))) →
    ∀ a : K → ℤ, (∀ k, 1 ≤ a k) →
      eventualValue (mixedDiff (fun _ : Fin n => Sum.elim a (0 : L → ℤ)) g) =
        eventualValue (mixedDiff (fun _ : Fin n => a) f)
namespace BlocksLeadSandwich
end BlocksLeadSandwich
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


