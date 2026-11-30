-- Prove2me | solution 1 for ThreeSum.WeightedGlobalPrefixPreparedHeader.count_header
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T18:27:41.087922+00:00
-- url     : https://prove2.me/submissions/331dde2c-56ef-4e6b-acb1-7ab46517ecdc

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f3.hex_0d.Def_Submission_Weighted_Global_TernaryArenaHeaderAgreement
import Definitions.hex_20.hex_f1.Def_Submission_Weighted_Global_LightTernaryPrefixPrepare
import Definitions.hex_3a.hex_3c.Def_Submission_Weighted_Global_TernaryPrefixPreparedHeader
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_00.hex_0d.Thm_ThreeSum_LightTernarySourceCountHost_Reads_update
import Theorems.hex_aa.hex_4d.Thm_ThreeSum_LightWeightedGlobalPrefixHeader_store_seg
import Theorems.hex_0f.hex_a9.Thm_ThreeSum_LightWeightedSourceCountHost_Reads_update
import Theorems.hex_36.hex_d7.Thm_ThreeSum_WeightedGlobalArenaHeaderAgreement_argv_agreement


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPrefixPreparedHeader
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaHeaderAgreement
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {p m F : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalPrefixPreparedHeader
theorem _root_.solution {ν : ℕ→ℤ} (I : Input) (j : ℕ)
    (maps : Fin F→WeightedGlobalCoverGoodMaps.Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (ret : ℤ)
    (hs : Seg ν (addr I.free I.capacity 1) (emittedHeader I p m F j Q ret)) :
    Seg (Function.update ν (addr I.free I.capacity 1+104)
      ((entries (r:=j+1) maps τ I).length:ℤ)) (addr I.free I.capacity 1)
      (setup (r:=j+1) maps τ cap Q I).argv :=by
  rw [← argv_agreement maps τ cap j Q I ret]
  exact LightWeightedGlobalPrefixHeader.store_seg hs 104 _
end ThreeSum.WeightedGlobalPrefixPreparedHeader
