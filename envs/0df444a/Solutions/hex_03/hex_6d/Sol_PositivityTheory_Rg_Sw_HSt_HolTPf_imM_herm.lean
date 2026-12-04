-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.HolTPf.imM_herm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:30:20.987479+00:00
-- url     : https://prove2.me/submissions/b3662455-a5b0-479f-84bc-af407a8128c6

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (Z : Matrix (Fin n) (Fin n) ℂ) : (imM Z).IsHermitian := by
  have hsc : star (-(Complex.I / 2)) = -(-(Complex.I / 2)) := by
    refine Complex.ext ?_ ?_ <;> simp <;> norm_num
  unfold imM
  rw [IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hsc,
    neg_smul, ← smul_neg, neg_sub]

