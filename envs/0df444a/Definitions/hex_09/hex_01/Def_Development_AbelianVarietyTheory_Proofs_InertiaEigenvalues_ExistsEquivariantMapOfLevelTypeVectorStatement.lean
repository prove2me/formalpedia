-- Prove2me | Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapOfLevelTypeVectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapOfLevelTypeVectorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:01.183647+00:00
-- url     : https://prove2.me/theorems/09019745-3ea1-5c40-8a6e-398415bfa919
-- title:
--   Exists Equivariant Map Of Level Type Vector Statement
-- statement:
--   Definitions and structural lemmas for Exists Equivariant Map Of Level Type Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivariantMapOfLevelTypeVectorStatement.lean

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapOfLevelTypeVector
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


