-- Prove2me | Definitions.hex_fe.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureCovolumeOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureCovolumeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:30.608478+00:00
-- url     : https://prove2.me/theorems/fedb951a-baef-5c71-a602-01f632b31a9c
-- title:
--   Euler Product Measure Covolume One
-- statement:
--   Definitions and structural lemmas for Euler Product Measure Covolume One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductMeasureCovolumeOne.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_ae.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjections
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Loc
section Glob
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [DecidableEq (HeightOneSpectrum (𝓞 F))]
end Glob
section Main
end Main
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure


