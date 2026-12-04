-- Prove2me | Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentContinuousIsoFixed
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentContinuousIsoFixed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:54.012573+00:00
-- url     : https://prove2.me/theorems/ab18ee26-531a-5067-85eb-90bb60d23cb6
-- title:
--   Local Component Continuous Iso Fixed
-- statement:
--   Definitions and structural lemmas for Local Component Continuous Iso Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalComponentContinuousIsoFixed.lean

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_f0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalIrreducibleFixedVectors
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenFamily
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
noncomputable section
namespace GlobalTheory.EigLocalSum
open GlobalTheory.PRep
end GlobalTheory.EigLocalSum


