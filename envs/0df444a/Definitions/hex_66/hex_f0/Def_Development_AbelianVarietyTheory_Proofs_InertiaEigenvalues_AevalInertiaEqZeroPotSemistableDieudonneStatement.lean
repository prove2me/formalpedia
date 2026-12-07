-- Prove2me | Definitions.hex_66.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalInertiaEqZeroPotSemistableDieudonneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalInertiaEqZeroPotSemistableDieudonneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:21:58.805106+00:00
-- url     : https://prove2.me/theorems/66f06966-91d0-57d8-8ee9-e798fc9dd276
-- title:
--   Aeval Inertia Eq Zero Pot Semistable Dieudonne Statement
-- statement:
--   Definitions and structural lemmas for Aeval Inertia Eq Zero Pot Semistable Dieudonne Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalInertiaEqZeroPotSemistableDieudonneStatement.lean

import Mathlib
import Definitions.hex_8a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalInertiaEqZeroPotSemistableDieudonne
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


