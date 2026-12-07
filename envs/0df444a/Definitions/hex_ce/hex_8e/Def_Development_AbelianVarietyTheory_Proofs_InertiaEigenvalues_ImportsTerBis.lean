-- Prove2me | Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerBis
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:30:45.200961+00:00
-- url     : https://prove2.me/theorems/ce8e89fa-cbb5-5f1a-aef3-cea259fe6bd5
-- title:
--   Imports Ter Bis
-- statement:
--   Definitions and structural lemmas for Imports Ter Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerBis.lean

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_fc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterLabelStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrimeStatement
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiDeRhamWeilDeligneStatement
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabRcAtMulUnr
import Definitions.hex_72.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLabelDeterminantStatement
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
namespace GlobalTheory.TieChiPin
end GlobalTheory.TieChiPin


