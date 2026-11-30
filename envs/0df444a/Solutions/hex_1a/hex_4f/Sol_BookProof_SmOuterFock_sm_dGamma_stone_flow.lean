-- Prove2me | solution 1 for BookProof.SmOuterFock.sm_dGamma_stone_flow
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-03T23:01:59.677277+00:00
-- url     : https://prove2.me/submissions/93ffae1e-e5ae-481b-b11e-dbe513a80dad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterSmOuterFock.lean — solution of BookProof.SmOuterFock.sm_dGamma_stone_flow
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Theorems.hex_17.hex_b4.Thm_BookProof_SmOuterFock_smFockCore_dense
import Theorems.hex_af.hex_26.Thm_BookProof_SmOuterFock_sm_dGamma_friedrichs_extension
import Theorems.hex_b6.hex_93.Thm_BookProof_StoneBridge_exists_stone_flow_of_positive
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.SmOuterFock




open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.StoneBridge
open BookProof.YangMillsFriedrichs

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) :
    ∃ (T : UnboundedSelfAdjoint smFockSpace) (U : ℝ → (smFockSpace →L[ℂ] smFockSpace)),
      IsStoneFlow T U := by

  obtain ⟨Dom, A, hA⟩ := sm_dGamma_friedrichs_extension P
  obtain ⟨T, U, _, _, hflow⟩ := exists_stone_flow_of_positive smFockCore_dense hA
  exact ⟨T, U, hflow⟩
