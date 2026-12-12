-- Prove2me | Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusComponentsOfUnimodularTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusComponentsOfUnimodularTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:59:40.582313+00:00
-- url     : https://prove2.me/theorems/e835a0f6-166d-52e7-81c5-cef7cef5e583
-- title:
--   Exists Torus Components Of Unimodular Tensor
-- statement:
--   Definitions and structural lemmas for Exists Torus Components Of Unimodular Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusComponentsOfUnimodularTensor.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_b2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorTorusPointOfComponentTuple
import Definitions.hex_21.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceMul
import Definitions.hex_06.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGtOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
namespace GlobalTheory.Mum.TensTor
end GlobalTheory.Mum.TensTor


