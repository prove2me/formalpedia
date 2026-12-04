-- Prove2me | Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:45.022662+00:00
-- url     : https://prove2.me/theorems/c668aeae-c9fe-51df-bef0-1aeb4176ffee
-- title:
--   Exists Add Char Conductor Max Ideal
-- statement:
--   Definitions and structural lemmas for Exists Add Char Conductor Max Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddCharConductorMaxIdeal.lean

import Mathlib
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial MeasureTheory Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.DZero.PsiM
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
end PsiM
end GlobalTheory.DZero


