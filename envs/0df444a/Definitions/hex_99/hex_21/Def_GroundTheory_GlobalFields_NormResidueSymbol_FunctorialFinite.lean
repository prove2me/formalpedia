-- Prove2me | Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:11:08.203566+00:00
-- url     : https://prove2.me/theorems/99212cf6-9487-52f4-ad60-5aa2b862c0aa
-- title:
--   Functorial Finite
-- statement:
--   Definitions and structural lemmas for Functorial Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/FunctorialFinite.lean

import Mathlib
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_cd.hex_fa.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_CompletionsOverBasisRepr
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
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
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K L]
  [Algebra K L'] [Algebra K' L'] [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] [IsGalois K' L']
  [IsMulCommutative (L' ≃ₐ[K'] L')]
end
end GroundTheory.Global


