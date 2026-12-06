-- Prove2me | Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:38.528578+00:00
-- url     : https://prove2.me/theorems/bfc6869f-825b-5ccb-9aaf-c328c90eb377
-- title:
--   Has Theta Prod
-- statement:
--   Definitions and structural lemmas for Has Theta Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasThetaProd.lean

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_fc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitModelToPlaceModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PPAS
open CechPic
end GlobalTheory.PPAS


