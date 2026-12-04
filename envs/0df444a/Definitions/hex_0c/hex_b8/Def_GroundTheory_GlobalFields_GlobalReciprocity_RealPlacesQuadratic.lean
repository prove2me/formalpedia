-- Prove2me | Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:23:40.6289+00:00
-- url     : https://prove2.me/theorems/0cb8fcf0-309b-5660-aeff-1611c8aac228
-- title:
--   Real Places Quadratic
-- statement:
--   Definitions and structural lemmas for Real Places Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
variable [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
end IdeleClassLimit
end
end GroundTheory.Global


