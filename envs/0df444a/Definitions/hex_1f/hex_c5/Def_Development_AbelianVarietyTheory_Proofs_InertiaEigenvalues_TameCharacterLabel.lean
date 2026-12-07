-- Prove2me | Definitions.hex_1f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterLabel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterLabel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:01:30.678736+00:00
-- url     : https://prove2.me/theorems/1fc53376-5857-5006-bdee-b8fcae32a4b1
-- title:
--   Tame Character Label
-- statement:
--   Definitions and structural lemmas for Tame Character Label, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameCharacterLabel.lean

import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_01.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalIntegerCongrTameGeneratorCharacterStatement
import Definitions.hex_e8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharacterTameStatement
import Definitions.hex_69.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharacterUnitValueStatement
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameUniformizerPowerStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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


