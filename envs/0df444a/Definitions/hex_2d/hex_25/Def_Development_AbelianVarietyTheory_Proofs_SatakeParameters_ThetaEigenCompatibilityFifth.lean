-- Prove2me | Definitions.hex_2d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityFifth
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityFifth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:44.261798+00:00
-- url     : https://prove2.me/theorems/2d25a8c4-1123-593f-9d7f-37bb78fb92a8
-- title:
--   Theta Eigen Compatibility Fifth
-- statement:
--   Definitions and structural lemmas for Theta Eigen Compatibility Fifth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaEigenCompatibilityFifth.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_0c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodLabelsRankPartParameterCuspidalStatement
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityEighthStatement
import Definitions.hex_41.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPlaceOutsideBadSetsStatement
import Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeTwistedCuspPartsStatement
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPlaceIsSplitStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


