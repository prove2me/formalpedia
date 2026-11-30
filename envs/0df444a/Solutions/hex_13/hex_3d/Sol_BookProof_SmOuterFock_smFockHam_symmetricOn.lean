-- Prove2me | solution 1 for BookProof.SmOuterFock.smFockHam_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-03T22:50:56.957445+00:00
-- url     : https://prove2.me/submissions/b3d39b43-9101-42d9-8a85-7ab0e892e722

-- Generated from ChapterSmOuterFock.lean — solution of BookProof.SmOuterFock.smFockHam_symmetricOn
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Theorems.hex_68.hex_79.Thm_BookProof_SmOuterFock_smSectorHam_symmetricOn
import Theorems.hex_87.hex_ea.Thm_BookProof_DirectSumEsa_dsOp_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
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

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) :
    SymmetricOn smFockCore (smFockHam P) := dsOp_symmetricOn _ fun n => smSectorHam_symmetricOn P n
