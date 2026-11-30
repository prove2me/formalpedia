-- Prove2me | solution 1 for Complex.comp_perm_mem_mvBetaConvergent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:27.661819+00:00
-- url     : https://prove2.me/submissions/72712be8-e6ab-441d-b1e4-af3bf2670959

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
theorem _root_.solution {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent)
    (σ : Equiv.Perm ι) : b ∘ σ ∈ mvBetaConvergent :=
  fun i ↦ hb (σ i)
end Complex
