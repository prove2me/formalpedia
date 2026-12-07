-- Prove2me | Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalKillsPotCrystallineOfKillsPotSemistableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalKillsPotCrystallineOfKillsPotSemistableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:48.206783+00:00
-- url     : https://prove2.me/theorems/a056ded4-f479-517d-a23f-d761e30cace5
-- title:
--   Aeval Kills Pot Crystalline Of Kills Pot Semistable Statement
-- statement:
--   Definitions and structural lemmas for Aeval Kills Pot Crystalline Of Kills Pot Semistable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalKillsPotCrystallineOfKillsPotSemistableStatement.lean

import Mathlib
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalKillsPotCrystallineOfKillsPotSemistable
import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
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
open Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations


