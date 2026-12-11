-- Prove2me | Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:21:30.831197+00:00
-- url     : https://prove2.me/theorems/16654e21-54e4-5446-8c04-bfc76aea31c4
-- title:
--   Cartier Sections Flat Base Change Linearly Disjoint
-- statement:
--   Definitions and structural lemmas for Cartier Sections Flat Base Change Linearly Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierSectionsFlatBaseChangeLinearlyDisjoint.lean

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsEmbedFunctionFieldRegularStatement
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFractionInjectiveOfTensorInjectiveStatement
import Definitions.hex_12.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChangeStatement
import Definitions.hex_6b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointOfFlatBaseChangeEmbedsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SecFlatBC
section Helpers
variable {R₁ F₁ : Type} [CommRing R₁] [CommRing F₁]
end Helpers
end GlobalTheory.SecFlatBC


