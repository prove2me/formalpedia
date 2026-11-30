-- Prove2me | Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:40:40.535821+00:00
-- url     : https://prove2.me/theorems/28319f72-5954-5463-8162-e935f6c9bb48
-- title:
--   Dz Ine Eq
-- statement:
--   Definitions and structural lemmas for Dz Ine Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzIneEq.lean

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped Pointwise
namespace DiscreteGroups.sglob.DzType
section Fix
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω]
  [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω]
local notation "LL" => IntermediateField.normalClosure E E' Ω
end Fix
end DiscreteGroups.sglob.DzType


