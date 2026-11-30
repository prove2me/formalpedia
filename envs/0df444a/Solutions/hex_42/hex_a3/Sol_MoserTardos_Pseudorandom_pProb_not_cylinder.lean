-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_not_cylinder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:25:30.866816+00:00
-- url     : https://prove2.me/submissions/c2e7b5f9-c444-4092-8363-feb44df6f85b

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_60.hex_8f.Thm_MoserTardos_Pseudorandom_pProb_not
public import Theorems.hex_20.hex_1c.Thm_MoserTardos_Pseudorandom_pProb_cylinder

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ¬ ∀ i ∈ S, ω i = x i) = 1 - ∏ i ∈ S, P i (x i) := by
  rw [pProb_not hP, pProb_cylinder hP]
end Pseudorandom
