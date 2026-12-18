-- Prove2me | Definitions.hex_04.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraCentreKeepsTypeSpacesAtLocalisationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraCentreKeepsTypeSpacesAtLocalisationsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:17:35.502474+00:00
-- url     : https://prove2.me/theorems/04947eaf-d981-50b9-8054-a3841e2a839b
-- title:
--   Group Algebra Centre Keeps Type Spaces At Localisations Statement
-- statement:
--   Definitions and structural lemmas for Group Algebra Centre Keeps Type Spaces At Localisations Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraCentreKeepsTypeSpacesAtLocalisationsStatement.lean

import Mathlib
import Definitions.hex_a8.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraCentreKeepsTypeSpacesAtLocalisations
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


