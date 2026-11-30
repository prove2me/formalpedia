-- Prove2me | solution 1 for BookProof.FockDiagonalGapChain.coe_eq_linearCombination
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-30T22:47:13.7264+00:00
-- url     : https://prove2.me/submissions/999e39f5-c574-48e4-8802-09b3a2e03504

-- Generated from ChapterFockDiagonalGapChain.lean — solution of BookProof.FockDiagonalGapChain.coe_eq_linearCombination
import Mathlib
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_d3.hex_7f.Def_ChapterScalaronFockGapChain
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.FockDiagonalGapChain



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicQuarticStability BookProof.FockCubicUnbounded
open BookProof.FockInteractionStability
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HermiteGalerkin
open BookProof.HermiteCore BookProof.ScalaronFockGapChain
open Module
open BookProof.HermiteGalerkin


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (b : HilbertBasis ℕ ℂ F) (x : finiteModeDomain b) :
    (x : F) = Finsupp.linearCombination ℂ (⇑b) ((modeBasis b).repr x) := by

  calc (x : F)
      = ((Finsupp.linearCombination ℂ (⇑(modeBasis b)) ((modeBasis b).repr x) :
          finiteModeDomain b) : F) := by
        rw [(modeBasis b).linearCombination_repr x]
    _ = Finsupp.linearCombination ℂ (⇑b) ((modeBasis b).repr x) := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum,
          AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul, modeBasis_coe]
