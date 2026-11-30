-- Prove2me | Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:57:50.758436+00:00
-- url     : https://prove2.me/theorems/d310c97c-b7b2-5085-a731-57885ff02e9a
-- title:
--   Conj Single Apply
-- statement:
--   Definitions and structural lemmas for Conj Single Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section Pw
variable {A : Type*} [Ring A]
noncomputable def Pw (T : Fin n → Fin n → A) : ℕ → Fin n → Fin n → A
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ c, T a c * Pw T m c b
end Pw
section Lie
variable {A : Type*} [Ring A] [Algebra ℂ A]
def eps (s : Bool) : ℂ := if s then -Complex.I else Complex.I
def TX (D : Mat n →+ A) (s : Bool) (X : Mat n) : A := (1 / 2 : ℂ) • (D X + eps s • D (Complex.I • X))
def Tc (D : Mat n →+ A) (s : Bool) (a b : Fin n) : A := TX D s (Matrix.single a b 1)
variable {D : Mat n →+ A}
def cs (s : Bool) : ℂ →+* ℂ := if s then RingHom.id ℂ else starRingEnd ℂ
end Lie
section Inv
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : Mat n →+ A}
end Inv
end GlobalTheory.CompanionTheory.RCalc


