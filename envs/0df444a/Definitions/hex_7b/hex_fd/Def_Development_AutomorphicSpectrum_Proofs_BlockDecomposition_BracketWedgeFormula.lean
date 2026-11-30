-- Prove2me | Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:23.731369+00:00
-- url     : https://prove2.me/theorems/7bfd8247-1bc9-587a-9bf9-5245e3729c02
-- title:
--   Bracket Wedge Formula
-- statement:
--   Definitions and structural lemmas for Bracket Wedge Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.RealMult.TorC
open CompanionTheory.D.LK (Pos)
section Abstract
variable {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι]
def br (x y : R) : R := x * y - y * x
def Dm (a c : ι → R) (A : ι → ι → ℂ) : R := ∑ i, ∑ k, A i k • (c k * a i)
variable {a c : ι → R}
end Abstract
section Car
variable {n : ℕ}
def tw (i j : Ix n) : ℂ := if keyR j < keyR i then -1 else 1
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Car
section Coefficients
variable {n : ℕ}
def bt (s a b : Bool) : ℂ :=
  if s then (if a then (if b then 1 else -1) else 0) else (if b then 0 else 1)
end Coefficients
section Units
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V}
end Units
end GlobalTheory.CompanionTheory.RealMult.TorC


