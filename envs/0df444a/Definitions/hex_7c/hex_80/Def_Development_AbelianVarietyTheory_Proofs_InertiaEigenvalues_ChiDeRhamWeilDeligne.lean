-- Prove2me | Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiDeRhamWeilDeligne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiDeRhamWeilDeligne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:59:01.532007+00:00
-- url     : https://prove2.me/theorems/7c801469-d0bf-5b1b-8c83-ab832e611f0a
-- title:
--   Chi De Rham Weil Deligne
-- statement:
--   Definitions and structural lemmas for Chi De Rham Weil Deligne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChiDeRhamWeilDeligne.lean

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_f2.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricCuspidalMultiplicityOneOfTwisted
import Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricRigidOfPin
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_6f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfPublishedInputsStatement
import Definitions.hex_6a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOneAwayFromType
import Definitions.hex_00.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexHostE
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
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
namespace GlobalTheory.ChiOneAbove
end GlobalTheory.ChiOneAbove


