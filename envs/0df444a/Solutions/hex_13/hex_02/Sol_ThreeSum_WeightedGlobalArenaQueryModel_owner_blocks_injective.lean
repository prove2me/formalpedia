-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaQueryModel.owner_blocks_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:37:04.19883+00:00
-- url     : https://prove2.me/submissions/10e66c9f-844a-43db-9405-626157ae9be3

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_aa.hex_25.Def_Submission_ThreeSum_TernaryAddressDecode
import Definitions.hex_2c.hex_57.Def_Submission_Weighted_Global_TernaryGoodOutputCatalog
import Definitions.hex_67.hex_c7.Def_Submission_ThreeSum_TernaryWantedBatchProvenance
import Definitions.hex_a2.hex_75.Def_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_4e.hex_01.Def_Submission_Weighted_Global_TernaryArenaQueryModel
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block
import Theorems.hex_fe.hex_4f.Thm_ThreeSum_TernaryWantedBatchProvenance_decode_injective


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaQueryModel
open TernaryJointType WeightedGlobalLocalParameters TernaryCoverLocal TernaryCoverHashes WeightedGlobalCoverGoodMaps
open TernaryWantedBatchIndex TernaryWantedBatchProvenance WeightedGlobalRepeatedWords
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {m p F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaQueryModel
theorem _root_.solution (maps : Fin F → Weight m p) (τ : ℕ) (targets : ℕ → ℤ)
    (positions : ℕ → ℕ) (n : ℕ) :
    Function.Injective (fun j : Fin (queries (r := r) maps τ targets positions n).length =>
      ((descriptor maps τ targets positions n j).1,block maps τ targets positions n j)) := by
  intro a b hab
  apply decode_injective p (4^fixedLength m) F r (WeightedGlobalGoodOutputCatalog.raws maps τ)
    (WeightedGlobalGoodOutputCatalog.wordCodes maps τ) (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) targets positions n
  change descriptor maps τ targets positions n a = descriptor maps τ targets positions n b
  apply Prod.ext
  · exact congrArg (fun x : ℕ × (Fin r → WeightedGlobalGoodOutputCatalog.Record m (Fin F)) => x.1) hab
  · have ha := descriptor_spec maps τ targets positions n a
    have hb := descriptor_spec maps τ targets positions n b
    apply List.ext_getElem (by omega)
    intro i hi hj
    have hir : i < r := by omega
    have hblock := congrFun (congrArg (fun x : ℕ × (Fin r → WeightedGlobalGoodOutputCatalog.Record m (Fin F)) => x.2) hab) ⟨i,hir⟩
    have hn : (WeightedGlobalGoodOutputCatalog.records maps τ).Nodup :=
      (WeightedGlobalGoodOutputCatalog.catalog maps τ).nodup_toList
    exact hn.getElem_inj_iff.mp hblock
end ThreeSum.WeightedGlobalArenaQueryModel
