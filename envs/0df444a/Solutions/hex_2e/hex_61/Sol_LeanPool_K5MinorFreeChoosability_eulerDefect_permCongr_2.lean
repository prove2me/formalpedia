-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.eulerDefect_permCongr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:20:49.879535+00:00
-- url     : https://prove2.me/submissions/a969d576-7d22-46c9-ba66-ac765fa47e4e

module
public import Definitions.hex_35.hex_c4.Def_LeanPool_K5MinorFreeChoosability_Planar_Orbits
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Theorems.hex_99.hex_e3.Thm_LeanPool_K5MinorFreeChoosability_cycleCount_permCongr
public import Theorems.hex_a7.hex_3c.Thm_LeanPool_K5MinorFreeChoosability_compSetoid_permCongr_iff
public import Theorems.hex_2c.hex_e3.Thm_LeanPool_K5MinorFreeChoosability_numClasses_congr_equiv


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {D : Type*}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution {D' : Type*} (e : D ≃ D') (σ α : Perm D) :
    eulerDefect (e.permCongr σ) (e.permCongr α) = eulerDefect σ α := by
  unfold eulerDefect numComponents
  rw [← permCongr_mul, cycleCount_permCongr, cycleCount_permCongr, cycleCount_permCongr,
    ← numClasses_congr_equiv e (compSetoid_permCongr_iff e σ α), Nat.card_congr e]
end LeanPool.K5MinorFreeChoosability
