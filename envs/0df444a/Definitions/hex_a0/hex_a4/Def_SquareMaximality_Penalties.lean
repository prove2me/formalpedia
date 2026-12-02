-- Prove2me | Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
-- name    : SquareMaximality_Penalties
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:00:52.416535+00:00
-- url     : https://prove2.me/theorems/a0a43a76-b93a-5ff3-9f5a-0da3d0b16549
-- title:
--   Penalties
-- statement:
--   Definitions and structural lemmas for Penalties, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
def RectangularAreaPenalty (κ : ℝ) : Prop :=
  ∀ ⦃n r s : ℕ⦄,
    0 < n → 0 < r → 0 < s → r ≤ s → n ^ 2 ≤ r * s →
      Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ)
        ≤ κ * ((r * s - n ^ 2 : ℕ) : ℝ)
def StrictRectangularAreaPenalty (κ : ℝ) : Prop :=
  ∀ ⦃n r s : ℕ⦄,
    0 < n → 0 < r → 0 < s → r ≤ s → n ^ 2 ≤ r * s →
      (r, s) ≠ (n, n) →
        Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ)
          < κ * ((r * s - n ^ 2 : ℕ) : ℝ)
def NormalizedHullPenalty (κ : ℝ) : Prop :=
  ∀ ⦃S : Finset Point⦄ ⦃r s : ℕ⦄,
    (inducedGrid S).Connected → IsRectHull S 0 0 r s →
      Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ)
        ≤ -κ * ((rectangle 0 0 r s \ S).card : ℝ)
structure MaximalityInputs (κ : ℝ) : Prop where
  rectangularPenalty : RectangularAreaPenalty κ
  hullPenalty : NormalizedHullPenalty κ
structure EqualityInputs (κ : ℝ) : Prop extends MaximalityInputs κ where
  strictRectangularPenalty : StrictRectangularAreaPenalty κ
end SquareMaximality


