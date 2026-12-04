-- Prove2me | Definitions.hex_48.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParahoricBlockTypeVectorCuspidalSupportTameCharaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParahoricBlockTypeVectorCuspidalSupportTameCharaStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:44:49.196967+00:00
-- url     : https://prove2.me/theorems/48688973-20ba-5bdb-8316-a86cf418f8a7
-- title:
--   Parahoric Block Type Vector Cuspidal Support Tame Chara Statement
-- statement:
--   Definitions and structural lemmas for Parahoric Block Type Vector Cuspidal Support Tame Chara Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParahoricBlockTypeVectorCuspidalSupportTameCharaStatement.lean

import Mathlib
import Definitions.hex_d7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParahoricBlockTypeVectorCuspidalSupportTameChara
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


