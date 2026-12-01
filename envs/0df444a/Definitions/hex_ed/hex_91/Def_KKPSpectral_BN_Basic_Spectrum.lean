-- Prove2me | Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
-- name    : KKPSpectral_BN_Basic_Spectrum
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:48:09.692158+00:00
-- url     : https://prove2.me/theorems/ed915546-73b3-5cac-b25e-3eed90dafdef
-- title:
--   Spectrum
-- statement:
--   Definitions and structural lemmas for Spectrum, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
noncomputable def eigs₀ (hA : A.IsHermitian) : Fin (Fintype.card n) → ℝ :=
  hA.eigenvalues₀
noncomputable def lambdaMax (hA : A.IsHermitian) [Nonempty n] : ℝ :=
  eigs₀ hA ⟨0, Fintype.card_pos⟩
noncomputable def lambdaSecond (hA : A.IsHermitian) [Nontrivial n] : ℝ :=
  eigs₀ hA ⟨1, Fintype.one_lt_card⟩
noncomputable def F (hA : A.IsHermitian) : ℝ :=
  if h0 : 0 < Fintype.card n then
    let t0 := (max (hA.eigenvalues₀ ⟨0, h0⟩) 0) ^ 2
    if h1 : 1 < Fintype.card n then
      t0 + (max (hA.eigenvalues₀ ⟨1, h1⟩) 0) ^ 2
    else t0
  else 0
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
end BN


