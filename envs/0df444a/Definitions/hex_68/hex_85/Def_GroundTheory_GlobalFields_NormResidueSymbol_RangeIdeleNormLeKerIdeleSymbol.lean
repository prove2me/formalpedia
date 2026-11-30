-- Prove2me | Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:34:11.348621+00:00
-- url     : https://prove2.me/theorems/688513a6-c63d-4ac7-9d1e-55378d54f810
-- title:
--   Range Idele Norm Le Ker Idele Symbol
-- statement:
--   Definitions and structural lemmas for Range Idele Norm Le Ker Idele Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeIdeleNormLeKerIdeleSymbol.lean

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_bc.hex_ad.Def_GroundTheory_GlobalFields_NormResidueSymbol_AbstractUnique
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Theorems.hex_22.hex_a7.Thm_GroundTheory_Global_eventually_units_le_ker_localSymbol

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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
abbrev galCommGroup : CommGroup (L ≃ₐ[K] L) :=
  { toGroup := (inferInstance : Group (L ≃ₐ[K] L)), mul_comm := mul_comm' }
attribute [local instance] galCommGroup
def ideleSymbol : IdeleGroup K →* (L ≃ₐ[K] L) :=
  IdeleMap.ideleMap (fun v ↦ localSymbol L v) (fun w ↦ infiniteLocalSymbol L w)
    (eventually_units_le_ker_localSymbol L)
variable {K}
end
end GroundTheory.Global


