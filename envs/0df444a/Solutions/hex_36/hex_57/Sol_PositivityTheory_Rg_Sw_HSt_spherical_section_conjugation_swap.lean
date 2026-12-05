-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.spherical_section_conjugation_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:40:34.920168+00:00
-- url     : https://prove2.me/submissions/1879f7c7-9ad2-48bc-840e-d47e49baa42f

import Mathlib
import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_1c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionConjugationSwap
import Theorems.hex_79.hex_17.Thm_PositivityTheory_Rg_Sw_HSt_det_c
import Theorems.hex_96.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_first_cayley_block_of_conjugation
import Theorems.hex_f3.hex_16.Thm_PositivityTheory_Rg_Sw_HSt_second_cayley_block_of_conjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (p q : ℕ) (e : ℤ) (y : GR n) : F0 p q e (cHom n y) = F0 q p e y := by
  simp only [F0, f0, det_c, first_cayley_block_of_conjugation, second_cayley_block_of_conjugation]
  ring
