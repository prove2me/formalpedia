-- Prove2me | solution 1 for BookProof.VielbeinFock.vielbeinFock_stone_flow
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T07:46:58.682969+00:00
-- url     : https://prove2.me/submissions/8ba50c1b-3c0a-472d-9b12-c88c2bb01eb4

import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Theorems.hex_eb.hex_79.Thm_BookProof_StoneBridge_exists_stone_flow_of_esa
import Theorems.hex_51.hex_3d.Thm_BookProof_VielbeinFock_vielbeinFockCore_dense
import Theorems.hex_cc.hex_78.Thm_BookProof_VielbeinFock_vielbeinFock_symmetric
import Theorems.hex_e9.hex_5e.Thm_BookProof_VielbeinFock_vielbeinFock_esa
-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.vielbeinFock_stone_flow
open BookProof.EsaClosure
open BookProof.StoneBridge
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section


theorem solution (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) :
    ∃ (T : UnboundedSelfAdjoint (vielbeinFock d))
      (U : ℝ → (vielbeinFock d →L[ℂ] vielbeinFock d)),
      IsSelfAdjointExtension (vielbeinFockHamiltonian M alpha d om) T.op ∧ IsStoneFlow T U := by
  exact BookProof.StoneBridge.exists_stone_flow_of_esa _ (BookProof.VielbeinFock.vielbeinFockCore_dense d)
    (BookProof.VielbeinFock.vielbeinFock_symmetric M alpha d om) (BookProof.VielbeinFock.vielbeinFock_esa M alpha d om)

