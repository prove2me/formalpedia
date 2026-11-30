-- Prove2me | solution 1 for BookProof.QuantumGravityFock.qgGhostCar_book
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:24:32.860988+00:00
-- url     : https://prove2.me/submissions/4713511f-2436-4427-8c6b-104a9e6dacd4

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
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Theorems.hex_25.hex_33.Thm_BookProof_QuantumGravityFock_qgGhostCar
import Theorems.hex_a0.hex_bb.Thm_BookProof_QuantumGravityFock_qgGhostCar_of_ne
-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGhostCar_book
open BookProof.FockSecondQuantization
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section


theorem solution (a b : Fin qgGhostModes) (z : QGGraded) :
    ghostOp (fermAnn a.val) (ghostOp (fermCre b.val) z)
        + ghostOp (fermCre b.val) (ghostOp (fermAnn a.val) z)
      = if a = b then z else 0 := by
  split_ifs with h
  · subst h
    exact BookProof.QuantumGravityFock.qgGhostCar a.val z
  · exact BookProof.QuantumGravityFock.qgGhostCar_of_ne (fun e => h (Fin.ext e)) z

