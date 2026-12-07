-- Prove2me | Definitions.hex_5c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceUnderIsPlaceOver
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceUnderIsPlaceOver
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:59.653213+00:00
-- url     : https://prove2.me/theorems/5c9e1e1c-4a8d-5218-bab7-8e7fbfa3198b
-- title:
--   Place Under Is Place Over
-- statement:
--   Definitions and structural lemmas for Place Under Is Place Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PlaceUnderIsPlaceOver.lean

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_e5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLocGaloisFactorsThrough
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


