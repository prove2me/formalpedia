-- Prove2me | Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:06.217062+00:00
-- url     : https://prove2.me/theorems/578ae98b-a83c-59e9-a17a-7c0b59755016
-- title:
--   Exists Good Rankin Selberg Place Set Superset Totally Co
-- statement:
--   Definitions and structural lemmas for Exists Good Rankin Selberg Place Set Superset Totally Co, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo.lean

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
noncomputable section
namespace GlobalTheory.RSNonvan.GoodSet
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
end GlobalTheory.RSNonvan.GoodSet
end


