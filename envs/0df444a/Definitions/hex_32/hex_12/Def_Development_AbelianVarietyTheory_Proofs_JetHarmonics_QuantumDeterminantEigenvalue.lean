-- Prove2me | Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:26:33.024455+00:00
-- url     : https://prove2.me/theorems/3212308f-dd6b-5177-abb1-a3cf969467ac
-- title:
--   Quantum Determinant Eigenvalue
-- statement:
--   Definitions and structural lemmas for Quantum Determinant Eigenvalue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumDeterminantEigenvalue.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_f7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FreeAlgebraActionCapelliDeterminantEqOperatorStatement
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_bd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsDiscreteSeriesGlModuleStatement
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransportStatement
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
namespace GlobalTheory.CapelliSmooth
end GlobalTheory.CapelliSmooth


