-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_pow_succ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:13.372732+00:00
-- url     : https://prove2.me/submissions/00164534-eb8d-424e-8cc1-fa0b19587500

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Theorems.hex_ca.hex_c1.Thm_SphereOddDegree_modelAlpha_pow_eq_zero_iff

set_option autoImplicit true
open Polynomial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (modelAlpha n) ^ (n + 1) = 0 := by
  rw [modelAlpha_pow_eq_zero_iff]
end SphereOddDegree
