-- Prove2me | Definitions.hex_68.hex_54.Def_InvariantMeasures_Defs
-- name    : InvariantMeasures_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T18:38:16.229721+00:00
-- url     : https://prove2.me/theorems/6854406c-f3af-5d69-a2d6-d9c3f6dbc227
-- title:
--   Symplectic form and canonical transformations
-- statement:
--   The standard symplectic form J on R^{2n} (block matrix [[0,I],[-I,0]], indexed by Fin n ⊕ Fin n) and IsSymplectic n S (Sᵀ J S = J, i.e. S is a linear canonical transformation preserving the symplectic form). The Liouville measure is Mathlib's Lebesgue volume. These formalize the precise coordinate-invariance core of the exploratory source problem.
-- source:
--   https://assumptionsofphysics.org/problems/015-InvariantMeasures

import Mathlib

namespace InvariantMeasures

open Matrix

/-- The standard symplectic form J on R^{2n}, indexed by Fin n ⊕ Fin n:
J(inl a, inr b) = δ_ab, J(inr a, inl b) = -δ_ab, else 0 (the block matrix [[0, I], [-I, 0]]). -/
def symplecticForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fun i j => match i, j with
    | Sum.inl a, Sum.inr b => if a = b then 1 else 0
    | Sum.inr a, Sum.inl b => if a = b then -1 else 0
    | _, _ => 0

/-- A linear canonical transformation: S preserves the symplectic form, Sᵀ J S = J. -/
def IsSymplectic (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  S.transpose * symplecticForm n * S = symplecticForm n

end InvariantMeasures


