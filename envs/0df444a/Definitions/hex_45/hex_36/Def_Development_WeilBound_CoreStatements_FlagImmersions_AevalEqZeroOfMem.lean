-- Prove2me | Definitions.hex_45.hex_36.Def_Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T03:10:56.445829+00:00
-- url     : https://prove2.me/theorems/45361ae0-d5ce-5c33-8f63-9ce9b98dc97c
-- title:
--   Aeval Eq Zero Of Mem
-- statement:
--   Definitions and structural lemmas for Aeval Eq Zero Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AevalEqZeroOfMem.lean

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
import Definitions.hex_a2.hex_4b.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMap
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics.Sq
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp SheetDecomposition
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CoordinateConeArithVar
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
variable {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
variable {L : Type} [Field L] [CharZero L]
end RootFieldNumerics.Sq


