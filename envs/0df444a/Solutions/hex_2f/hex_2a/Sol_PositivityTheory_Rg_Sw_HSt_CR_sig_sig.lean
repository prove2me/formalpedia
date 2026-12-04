-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.sig_sig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:43:04.980485+00:00
-- url     : https://prove2.me/submissions/ad857c64-6cce-4dfd-a821-5ae0aa86b96b

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_eq
import Theorems.hex_ef.hex_d0.Thm_PositivityTheory_Rg_Sw_HSt_CR_JJ_mul_JJ
import Theorems.hex_d0.hex_e6.Thm_PositivityTheory_Rg_Sw_LVs_II_JJ_conjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
theorem solution (X : M2 n) : sig (sig X) = X := by
  have h1 : ∀ B : M2 n, JJ n * (JJ n * B) = -B := by
    intro B
    rw [← Matrix.mul_assoc, PositivityTheory.Rg.Sw.HSt.CR.JJ_mul_JJ, Matrix.neg_mul, Matrix.one_mul]
  rw [PositivityTheory.Rg.Sw.HSt.CR.sig_eq, PositivityTheory.Rg.Sw.HSt.CR.sig_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    PositivityTheory.Rg.Sw.LVs.II.JJ_conjTranspose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    h1, PositivityTheory.Rg.Sw.HSt.CR.JJ_mul_JJ, Matrix.mul_one]

