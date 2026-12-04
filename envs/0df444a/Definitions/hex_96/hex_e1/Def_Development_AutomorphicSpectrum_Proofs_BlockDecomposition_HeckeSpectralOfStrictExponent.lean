-- Prove2me | Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:58.414524+00:00
-- url     : https://prove2.me/theorems/96e1b76c-ebd9-5cc9-a102-0458964cc5d0
-- title:
--   Hecke Spectral Of Strict Exponent
-- statement:
--   Definitions and structural lemmas for Hecke Spectral Of Strict Exponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeSpectralOfStrictExponent.lean

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_98.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeftStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRightStatement
import Definitions.hex_c6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvectorStatement
import Definitions.hex_3f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
namespace GlobalTheory.CompanionTheory.HeckeBound
end GlobalTheory.CompanionTheory.HeckeBound


