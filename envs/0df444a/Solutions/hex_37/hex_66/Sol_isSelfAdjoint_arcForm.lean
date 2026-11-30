-- Prove2me | solution 1 for isSelfAdjoint_arcForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:11.831845+00:00
-- url     : https://prove2.me/submissions/b18f61d2-1388-4ce3-bad1-22bda19ff508

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (U : E →L[ℂ] E) (c : ℝ) : IsSelfAdjoint (arcForm U c) := by
  unfold arcForm
  rw [IsSelfAdjoint, star_add, star_smul, star_smul, star_sub, star_sub, star_sub, star_star,
    star_smul, star_one]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [neg_smul, ← smul_neg, neg_sub, sub_right_comm]
