-- Prove2me | Definitions.hex_7c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesMeasurePreservingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesMeasurePreservingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:59.813948+00:00
-- url     : https://prove2.me/theorems/7cb5e2dc-524b-5b75-9690-7eed459ad7c3
-- title:
--   Hermitian Coordinates Measure Preserving Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Coordinates Measure Preserving Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesMeasurePreservingStatement.lean

import Mathlib
import Definitions.hex_48.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesMeasurePreserving
import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal


