-- Prove2me | Definitions.hex_b7.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivA
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T17:29:03.835182+00:00
-- url     : https://prove2.me/theorems/b7891ca7-e834-5661-9b97-864354144d9e
-- title:
--   Base Unif Univ A
-- statement:
--   Definitions and structural lemmas for Base Unif Univ A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifUnivA.lean

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
namespace SheetDecomposition.Univ
end SheetDecomposition.Univ


