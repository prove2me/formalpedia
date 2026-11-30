-- Prove2me | solution 1 for BookProof.QedFockGapChain.diagOnePart_quadForm_basis
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T23:46:35.87427+00:00
-- url     : https://prove2.me/submissions/7c15014f-a8fd-4cd1-a721-6916e719379f

-- Generated from ChapterQedFockGapChain.lean — solution of BookProof.QedFockGapChain.diagOnePart_quadForm_basis
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Theorems.hex_ce.hex_e2.Thm_BookProof_FockDiagonalGapChain_inner_self_ofReal
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.QedFockGapChain



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.FockDiagonalGapChain BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.HermiteGalerkin


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) (k : ℕ) :
    quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) (modeBasis b k) = w k := by

  have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
  have hq : quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) (modeBasis b k)
      = (inner ℂ ((modeBasis b k : finiteModeDomain b) : F)
          ((diagOnePart b w (modeBasis b k) : finiteModeDomain b) : F) : ℂ).re := rfl
  rw [hq, diagOnePart_basis, Submodule.coe_smul, modeBasis_coe, inner_smul_right,
    inner_self_ofReal, hnorm]
  simp
