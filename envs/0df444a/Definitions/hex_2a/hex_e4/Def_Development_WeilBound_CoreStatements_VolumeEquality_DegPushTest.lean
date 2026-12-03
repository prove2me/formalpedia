-- Prove2me | Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:01:01.090977+00:00
-- url     : https://prove2.me/theorems/2ae46064-d692-5b90-86a2-9ad02d661efc
-- title:
--   Deg Push Test
-- statement:
--   Definitions and structural lemmas for Deg Push Test, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushTest.lean

import Definitions.hex_34.hex_cd.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTestA
import Definitions.hex_7c.hex_9a.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTestB
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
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
namespace SheetDecomposition
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal intNum mixedDiff diffStep)
variable {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : RootModel Ψ N)
end SheetDecomposition


