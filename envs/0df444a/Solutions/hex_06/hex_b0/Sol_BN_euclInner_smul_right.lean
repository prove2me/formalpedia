-- Prove2me | solution 1 for BN.euclInner_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:52:11.958238+00:00
-- url     : https://prove2.me/submissions/c96e2d09-ee06-4328-aad6-4a27232dc022

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace

set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (x y : EuclideanSpace ℝ n) (c : ℝ) :
    euclInner x (c • y) = c * euclInner x y :=
  real_inner_smul_right x y c
end BN
