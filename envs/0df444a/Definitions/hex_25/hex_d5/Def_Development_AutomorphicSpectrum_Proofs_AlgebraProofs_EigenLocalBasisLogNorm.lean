-- Prove2me | Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenLocalBasisLogNorm
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenLocalBasisLogNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:39.159757+00:00
-- url     : https://prove2.me/theorems/25d57afa-ce40-5cfc-afe3-069c2f3ea454
-- title:
--   Eigen Local Basis Log Norm
-- statement:
--   Definitions and structural lemmas for Eigen Local Basis Log Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_60.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat
namespace LieEigenProjections
section Proj
variable {E K U : Type} [Field E] [NumberField E] [Field K] [AddCommGroup U] [Module K U]
end Proj
end LieEigenProjections
section Core
variable {E K U : Type} [Field E] [NumberField E] [Field K] [CharZero K] [AddCommGroup U] [Module K U]
end Core
end GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat


