-- Prove2me | Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
-- name    : KKPSpectral_BN_Spectral_Interlace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:49:46.132861+00:00
-- url     : https://prove2.me/theorems/f3b7fe11-5ee5-558e-9cfe-70146add2b7c
-- title:
--   Interlace
-- statement:
--   Definitions and structural lemmas for Interlace, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
noncomputable def euclInner (x y : EuclideanSpace ℝ n) : ℝ :=
  Inner.inner (𝕜 := ℝ) x y
def rayleighOnSpanPair (A : Matrix n n ℝ) (i j : n) : Set ℝ :=
  { t | ∃ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) ∧
        ∑ k, x k ^ 2 = 1 ∧ t = x ⬝ᵥ A *ᵥ x }
end BN


