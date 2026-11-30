-- Prove2me | Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
-- name    : BN_Spectral_Interlace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:12:59.679216+00:00
-- url     : https://prove2.me/theorems/1357e9b0-b2d7-58e5-a6e6-e447b58ab59a
-- title:
--   Interlace
-- statement:
--   Definitions and structural lemmas for Interlace, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
set_option autoImplicit true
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


