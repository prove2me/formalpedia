-- Prove2me | solution 1 for GroundTheory.Global.range_ideleNorm_le_ker_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:25:57.789722+00:00
-- url     : https://prove2.me/submissions/9aa1cbf8-6cc7-4212-8f9e-31e26a6eb908

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_bc.hex_ad.Def_GroundTheory_GlobalFields_NormResidueSymbol_AbstractUnique
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Theorems.hex_15.hex_e5.Thm_GroundTheory_Global_IdeleNorm_mem_range_ideleNorm_iff_forall
import Theorems.hex_22.hex_a7.Thm_GroundTheory_Global_eventually_units_le_ker_localSymbol
import Theorems.hex_82.hex_fb.Thm_GroundTheory_Global_range_finiteLocalNorm_le_ker_localSymbol
import Theorems.hex_73.hex_8a.Thm_GroundTheory_Global_range_infiniteLocalNorm_le_ker_infiniteLocalSymbol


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
theorem _root_.solution : (ideleNorm K L).range ≤ (ideleSymbol K L).ker := by
  intro x hx
  obtain ⟨hf, hi⟩ := (IdeleNorm.mem_range_ideleNorm_iff_forall L x).1 hx
  exact IdeleMap.ideleMap_eq_one_of_forall_mem (G := L ≃ₐ[K] L) (fun v ↦ localSymbol L v) (fun w ↦ infiniteLocalSymbol L w)
    (eventually_units_le_ker_localSymbol L)
    (fun v ↦ (IdeleNorm.finiteLocalNorm L v).range)
    (fun w ↦ (IdeleNorm.infiniteLocalNorm L w).range)
    (fun v ↦ range_finiteLocalNorm_le_ker_localSymbol L v)
    (fun w ↦ range_infiniteLocalNorm_le_ker_infiniteLocalSymbol L w) hf hi
end GroundTheory.Global
