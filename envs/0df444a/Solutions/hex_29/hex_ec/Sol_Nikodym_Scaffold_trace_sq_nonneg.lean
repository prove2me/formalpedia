-- Prove2me | solution 1 for Nikodym.Scaffold.trace_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:15.477064+00:00
-- url     : https://prove2.me/submissions/c7a88f56-38de-458a-bb51-1f2ec2762ff5

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x : R) : 0 ≤ trace σ (x ^ 2) :=
  Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; positivity
end Nikodym.Scaffold
