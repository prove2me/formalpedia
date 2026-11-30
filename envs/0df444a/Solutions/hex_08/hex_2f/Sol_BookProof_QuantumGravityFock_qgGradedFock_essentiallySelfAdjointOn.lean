-- Prove2me | solution 1 for BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:41:05.273098+00:00
-- url     : https://prove2.me/submissions/d093d9cb-17c7-4582-8c26-630435bfdce4

import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Theorems.hex_90.hex_de.Thm_BookProof_NavierStokesFlow_FockOfFock_lpDiag_hasZeroDeficiencyOn
-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section


theorem solution (omega g : ℕ → ℝ) :
    EssentiallySelfAdjointOn (lpFiniteModes GradedIdx)
      ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g)) := by
  obtain ⟨h1, h2⟩ := BookProof.NavierStokesFlow.FockOfFock.lpDiag_hasZeroDeficiencyOn (qgGradedSymbol omega g)
  constructor
  · intro w hw
    apply h1 w
    intro v
    rw [inner_smul_right]
    exact hw v
  · intro w hw
    apply h2 w
    intro v
    rw [inner_neg_right, inner_smul_right, ← neg_mul]
    exact hw v

