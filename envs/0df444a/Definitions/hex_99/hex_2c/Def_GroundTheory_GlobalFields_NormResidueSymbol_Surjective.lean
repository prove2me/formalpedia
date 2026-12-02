-- Prove2me | Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_Surjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:09:08.231205+00:00
-- url     : https://prove2.me/theorems/992c3682-4a17-56cb-a681-03d7a0612eeb
-- title:
--   Surjective
-- statement:
--   Definitions and structural lemmas for Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Surjective.lean

import Mathlib
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
section Trivial
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
end Trivial
universe u
section Cyclic
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
end Cyclic
section Surjective
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
attribute [local instance] galCommGroup
end Surjective
end
end GroundTheory.Global


