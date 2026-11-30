-- Prove2me | Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T18:36:22.123515+00:00
-- url     : https://prove2.me/theorems/73bc30ad-9ce3-5c20-a599-a4d81a74e5c9
-- title:
--   Local Mass Formula
-- statement:
--   Definitions and structural lemmas for Local Mass Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMassFormula.lean

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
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
namespace GlobalTheory.CompanionTheory.SW.LocBin
open GlobalTheory.CompanionTheory.SW.GBall
end GlobalTheory.CompanionTheory.SW.LocBin


