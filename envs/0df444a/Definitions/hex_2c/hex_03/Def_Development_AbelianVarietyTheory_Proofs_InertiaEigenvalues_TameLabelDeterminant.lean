-- Prove2me | Definitions.hex_2c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLabelDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLabelDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:39.553827+00:00
-- url     : https://prove2.me/theorems/2c036084-4672-5190-b5ab-c37b55e6e7e8
-- title:
--   Tame Label Determinant
-- statement:
--   Definitions and structural lemmas for Tame Label Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameLabelDeterminant.lean

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjGenTransportExists
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneLocalComponentDetStatement
import Definitions.hex_99.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitaryStatement
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_20.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlacesCompletionStatement
import Definitions.hex_33.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjSelfDualHeckeCharConjugatePlaceComponentInvStatement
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
namespace GlobalTheory.LabConjPlace
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep GlobalTheory.SmGL
end GlobalTheory.LabConjPlace


