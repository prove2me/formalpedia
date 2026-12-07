-- Prove2me | Definitions.hex_e8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharacterTameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharacterTameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:19:51.8195+00:00
-- url     : https://prove2.me/theorems/e820fb6e-34b8-587c-a520-8bcbf423ef24
-- title:
--   Split Character Tame Statement
-- statement:
--   Definitions and structural lemmas for Split Character Tame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitCharacterTameStatement.lean

import Mathlib
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharacterTame
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


