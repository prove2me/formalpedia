-- Prove2me | Definitions.hex_d4.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_HasLocalLanglandsIffOfPlaceIso
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_HasLocalLanglandsIffOfPlaceIso
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:05:19.944506+00:00
-- url     : https://prove2.me/theorems/d4710817-466b-5b2f-9799-d3592bf59993
-- title:
--   Has Local Langlands Iff Of Place Iso
-- statement:
--   Definitions and structural lemmas for Has Local Langlands Iff Of Place Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/HasLocalLanglandsIffOfPlaceIso.lean

import Definitions.hex_ff.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDDefs
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_22.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuationStatement
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
section SlopeTestRemainingChoices
open Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N Polynomial GlobalTheory.Pst UpperTheory.V
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end SlopeTestRemainingChoices


