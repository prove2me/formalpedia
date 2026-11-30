-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pw_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:54:14.956548+00:00
-- url     : https://prove2.me/submissions/4e2d60f4-7d7e-4c50-8eee-9aa540d8c3c5

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
omit [DecidableEq ι]
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (ω : ι → α) : 0 ≤ pw P ω :=
  prod_nonneg fun i _ => hP.1 i (ω i)
end Pseudorandom
