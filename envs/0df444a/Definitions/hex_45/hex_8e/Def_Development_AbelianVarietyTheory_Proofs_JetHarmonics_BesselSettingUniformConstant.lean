-- Prove2me | Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstant
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:18.254344+00:00
-- url     : https://prove2.me/theorems/458ee981-04c6-5933-8518-0def9e6c6b29
-- title:
--   Bessel Setting Uniform Constant
-- statement:
--   Definitions and structural lemmas for Bessel Setting Uniform Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSettingUniformConstant.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_cb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFormalDegreePairingStatement
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFormalDegreeIdentityStatement
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficientStatement
import Definitions.hex_8d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPairStatement
import Definitions.hex_1e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairingStatement
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapConditionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.BesselNormSq
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end GlobalTheory.BesselNormSq


