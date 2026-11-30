-- Prove2me | solution 1 for BookProof.NsOuterFock.coordEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-27T05:49:36.621265+00:00
-- url     : https://prove2.me/submissions/565f5924-5f38-498d-8050-1c443de9784c

-- Generated from ChapterNsOuterFockFarisLavine.lean — solution of BookProof.NsOuterFock.coordEquiv_apply
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
open BookProof.NsOuterFock




open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.SqSumOuterFamily

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {n : ℕ} (p : Fin n) (l : NsLoc) :
    coordEquiv n (p, l) = coordOf p l := rfl
