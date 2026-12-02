-- Prove2me | solution 1 for GroundTheory.Global.isOpen_ker_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:29:40.949895+00:00
-- url     : https://prove2.me/submissions/e85eed8d-c56f-4943-915c-9bab4754406f

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_bc.hex_ad.Def_GroundTheory_GlobalFields_NormResidueSymbol_AbstractUnique
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Theorems.hex_a8.hex_03.Thm_GroundTheory_Global_continuous_ideleSymbol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
attribute [local instance] galCommGroup
variable {K}
namespace GroundTheory.Global
theorem _root_.solution : IsOpen ((ideleSymbol K L).ker : Set (IdeleGroup K)) := by
  rw [MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage (continuous_ideleSymbol L)
end GroundTheory.Global
