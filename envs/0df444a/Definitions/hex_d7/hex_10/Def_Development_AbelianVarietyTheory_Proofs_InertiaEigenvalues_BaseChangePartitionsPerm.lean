-- Prove2me | Definitions.hex_d7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPerm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPerm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:56:46.35126+00:00
-- url     : https://prove2.me/theorems/d7109513-5eaa-51fe-945a-eab9e3c772c5
-- title:
--   Base Change Partitions Perm
-- statement:
--   Definitions and structural lemmas for Base Change Partitions Perm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangePartitionsPerm.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_e8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwistStatement
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChange
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitBCOfGalIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
namespace GlobalTheory.BCPerm
end GlobalTheory.BCPerm


