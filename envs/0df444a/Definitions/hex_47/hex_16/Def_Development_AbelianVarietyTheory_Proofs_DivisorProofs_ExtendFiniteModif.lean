-- Prove2me | Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendFiniteModif
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendFiniteModif
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:36:53.665488+00:00
-- url     : https://prove2.me/theorems/4716380d-90a9-5dc6-b225-28027502ce5b
-- title:
--   Extend Finite Modif
-- statement:
--   Definitions and structural lemmas for Extend Finite Modif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendFiniteModif.lean

import Mathlib
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfCompEq
import Definitions.hex_33.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraitsStatement
import Definitions.hex_01.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


