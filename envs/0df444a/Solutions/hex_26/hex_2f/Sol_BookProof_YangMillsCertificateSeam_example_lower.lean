-- Prove2me | solution 1 for BookProof.YangMillsCertificateSeam.example_lower
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T13:26:50.516656+00:00
-- url     : https://prove2.me/submissions/f851cf7e-c864-4911-9564-0e63a4947535

-- Generated from ChapterYangMillsCertificateSeam.lean — solution of BookProof.YangMillsCertificateSeam.example_lower
import Mathlib
import Definitions.hex_68.hex_76.Def_ChapterYangMillsCertificateSeam
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
import Definitions.hex_1c.hex_ec.Def_ChapterSchurGershgorinGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
open BookProof.YangMillsCertificateSeam



noncomputable section


open BookProof.SirkCertificateReader
open BookProof.SchurGershgorin
open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.TruncationGapLift
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain
open BookProof.ChapterElectroweakFieldStrength

variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

set_option maxHeartbeats 1000000 in

theorem solution : exampleRecord.lowerQ = 1902 / 1000 := by
  norm_num [MatrixBoundRecord.lowerQ, MatrixBoundRecord.muQ, MatrixBoundRecord.epsQ,
    exampleRecord, Decimal.toQ]
