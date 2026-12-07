-- Prove2me | solution 2 for normalizeToPMF_prob
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:57:12.023383+00:00
-- url     : https://prove2.me/submissions/7d125be6-53e7-440a-83d5-45d9e7a64151

module
public import Definitions.hex_32.hex_b2.Def_LeanPool_FormalLearningTheory_PureMath_KLDivergence
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_5e.hex_a6.Def_LeanPool_FormalLearningTheory_PureMath_ApproxMinimax
set_option autoImplicit true
@[expose] public section
public section
open Finset
noncomputable section
theorem solution {C : Type*} [Fintype C] [Nonempty C]
    (w : C → ℝ) (hw : ∀ c, 0 < w c) (c : C) :
    (normalizeToPMF w hw).prob c = w c / ∑ c' : C, w c' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
