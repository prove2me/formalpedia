-- Prove2me | Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:02:49.0475+00:00
-- url     : https://prove2.me/theorems/0a8781b3-9e18-5db4-892f-59b08aab42cf
-- title:
--   Clifford Highest Weight Vector
-- statement:
--   Definitions and structural lemmas for Clifford Highest Weight Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
section Cl
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
def uF (a b : Fin n) : A := ∑ e, g a e * g e b
variable {g}
variable (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
include hg
variable (g) in

def sF (a b : Fin n) : A := (1 / 2 : ℂ) • uF g a b - if a = b then ((n : ℂ) / 2) • (1 : A) else 0
end Cl
section Sq
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
end Sq
section Misc
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
end Misc
section Ring
variable {n : ℕ} {R : Type} [Ring R]
end Ring
section Gel
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
end Gel
end GlobalTheory.CompanionTheory.DiracK


