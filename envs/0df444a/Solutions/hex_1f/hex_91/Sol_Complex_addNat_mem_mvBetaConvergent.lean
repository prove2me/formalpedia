-- Prove2me | solution 1 for Complex.addNat_mem_mvBetaConvergent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:23.621627+00:00
-- url     : https://prove2.me/submissions/a709e7e6-659c-4d25-824f-775382184e57

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic

set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Complex
theorem _root_.solution {b : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (m : ι → ℕ) : (fun i ↦ b i + (m i : ℂ)) ∈ mvBetaConvergent := by
  intro i
  norm_num
  exact add_pos_of_pos_of_nonneg (hb i) (Nat.cast_nonneg _)
end Complex
