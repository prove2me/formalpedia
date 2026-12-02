-- Prove2me | Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
-- name    : KKPSpectral_BN_Spectral_Variational
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T11:57:29.241418+00:00
-- url     : https://prove2.me/theorems/b8d1e02c-e444-590f-9cc8-0653125150ee
-- title:
--   Variational
-- statement:
--   Definitions and structural lemmas for Variational, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
end
end BN


