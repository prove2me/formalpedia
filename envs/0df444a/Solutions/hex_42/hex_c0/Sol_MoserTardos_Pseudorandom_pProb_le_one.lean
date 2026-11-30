-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:49:14.234144+00:00
-- url     : https://prove2.me/submissions/02a87429-ca98-4758-ab0e-8f422acc59b3

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_8a.hex_1a.Thm_MoserTardos_Pseudorandom_pE_const
public import Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (S : (ι → α) → Prop) : pProb P S ≤ 1 := by
  classical
  unfold pProb
  calc _ ≤ pE P (fun _ => (1 : ℝ)) := pE_mono hP fun ω => by split_ifs <;> norm_num
    _ = 1 := pE_const hP 1
end Pseudorandom
