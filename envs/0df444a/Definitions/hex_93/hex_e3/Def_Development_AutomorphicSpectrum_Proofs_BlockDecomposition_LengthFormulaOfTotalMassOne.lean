-- Prove2me | Definitions.hex_93.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T11:43:33.820624+00:00
-- url     : https://prove2.me/theorems/93e31aae-5425-5324-bacf-5da8b1399f9c
-- title:
--   Length Formula Of Total Mass One
-- statement:
--   Definitions and structural lemmas for Length Formula Of Total Mass One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFormulaOfTotalMassOne.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
import Definitions.hex_2b.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cocompactness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.Mass.Rank
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
end GlobalTheory.CompanionTheory.Mass.Rank


