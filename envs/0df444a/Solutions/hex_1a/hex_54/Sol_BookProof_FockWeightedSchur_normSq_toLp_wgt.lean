-- Prove2me | solution 1 for BookProof.FockWeightedSchur.normSq_toLp_wgt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:25.599834+00:00
-- url     : https://prove2.me/submissions/335236de-5651-40b0-990e-33686862be07

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.normSq_toLp_wgt
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Theorems.hex_7f.hex_6d.Thm_BookProof_FockOneParticleGap_norm_toLp_sq
open BookProof.FockSecondQuantization
open BookProof.FockWeightedSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}
theorem solution (u : FockAlg) :
    ‖toLp (wgt w u)‖ ^ 2 = ∑ α ∈ u.support, wSym w α ^ 2 * ‖u α‖ ^ 2 := by
  classical
  rw [BookProof.FockOneParticleGap.norm_toLp_sq]
  calc
    ∑ α ∈ (wgt w u).support, ‖wgt w u α‖ ^ 2
        = ∑ α ∈ u.support, ‖wgt w u α‖ ^ 2 := by
          apply Finset.sum_subset
          · exact Finsupp.support_onFinset_subset
          · intro α hα hnot
            rw [Finsupp.notMem_support_iff.mp hnot]
            simp
    _ = ∑ α ∈ u.support, wSym w α ^ 2 * ‖u α‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro α hα
      simp only [wgt, Finsupp.onFinset_apply, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]

