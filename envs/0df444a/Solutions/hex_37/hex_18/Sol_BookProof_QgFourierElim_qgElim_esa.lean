-- Prove2me | solution 1 for BookProof.QgFourierElim.qgElim_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T23:30:26.282342+00:00
-- url     : https://prove2.me/submissions/c35af402-8d2b-4c4c-8016-d27fcd4dac14

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.qgElim_esa
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (W : WallPot) (g : ℝ) :
    EssentiallySelfAdjointOn (secN W (qgElimModes g)).dom (secData W (qgElimModes g)).ext := qgContinuum_essentiallySelfAdjointOn W g
