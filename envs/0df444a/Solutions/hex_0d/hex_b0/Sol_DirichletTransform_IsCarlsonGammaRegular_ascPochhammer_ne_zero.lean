-- Prove2me | solution 1 for DirichletTransform.IsCarlsonGammaRegular.ascPochhammer_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:11.549067+00:00
-- url     : https://prove2.me/submissions/844d2be1-67f7-4a96-a169-07a804521065

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
open Complex
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
namespace IsCarlsonGammaRegular
theorem _root_.solution {w : ℂ}
    (hw : IsCarlsonGammaRegular w) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  apply hw m
  linear_combination hm
end IsCarlsonGammaRegular
end DirichletTransform
