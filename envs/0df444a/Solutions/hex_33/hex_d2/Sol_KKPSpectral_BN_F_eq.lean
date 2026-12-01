-- Prove2me | solution 1 for KKPSpectral.BN.F_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:48.47037+00:00
-- url     : https://prove2.me/submissions/ac6ae06b-ca64-40ef-8f68-8cb725c2df7c

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian) [Nontrivial n] :
    F hA = (max (lambdaMax hA) 0) ^ 2 + (max (lambdaSecond hA) 0) ^ 2 := by
  have h1 : 1 < Fintype.card n := Fintype.one_lt_card
  have h0 : 0 < Fintype.card n := Nat.zero_lt_of_lt h1
  unfold F lambdaMax lambdaSecond eigs₀
  rw [dif_pos h0, dif_pos h1]
end BN
