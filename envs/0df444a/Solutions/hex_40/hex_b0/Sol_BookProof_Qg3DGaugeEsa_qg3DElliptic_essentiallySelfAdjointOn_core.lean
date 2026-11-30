-- Prove2me | solution 1 for BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-05T23:47:11.525784+00:00
-- url     : https://prove2.me/submissions/e9129b75-9201-4839-81ba-a843945fdb0b

-- Generated from ChapterQg3DGaugeEsa.lean — solution of BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Theorems.hex_1a.hex_53.Thm_BookProof_Qg3DGaugeEsa_qgSigned_essentiallySelfAdjointOn_core
open BookProof.Qg3DGaugeEsa




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution :
    EssentiallySelfAdjointOn (polyGaussCore (d := 84))
      (qg3DEllipticHamiltonian (coreRepPoly 84)) := qgSigned_essentiallySelfAdjointOn_core qgKappaElliptic
