-- Prove2me | solution 1 for Complex.mvBeta_eq_one_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:47.199597+00:00
-- url     : https://prove2.me/submissions/ab4be6a4-740a-46e2-8bea-11a0074e8a6a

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
namespace Complex
theorem _root_.solution [Unique ι] {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b = 1 := by
  have hG : Gamma (b default) ≠ 0 := Gamma_ne_zero_of_re_pos (hb default)
  simp [mvBeta, hG]
end Complex
