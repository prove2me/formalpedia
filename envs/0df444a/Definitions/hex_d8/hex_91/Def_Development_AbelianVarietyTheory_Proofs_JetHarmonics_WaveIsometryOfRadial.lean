-- Prove2me | Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:52:59.444879+00:00
-- url     : https://prove2.me/theorems/d891e82f-eb62-5d5f-92f0-064494accf9c
-- title:
--   Wave Isometry Of Radial
-- statement:
--   Definitions and structural lemmas for Wave Isometry Of Radial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveIsometryOfRadial.lean

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometryOfBounded
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Definitions.hex_f8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlaneWaveBoundOfCompactPositivity
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PointwiseBound
noncomputable section
section Wave
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants
end Wave
section Extension
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end Extension
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants NumberField MeasureTheory
open scoped ComplexOrder
end
end GlobalTheory.PointwiseBound


