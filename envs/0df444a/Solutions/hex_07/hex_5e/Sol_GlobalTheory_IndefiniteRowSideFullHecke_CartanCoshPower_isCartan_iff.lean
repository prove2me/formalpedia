-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.isCartan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:34.542759+00:00
-- url     : https://prove2.me/submissions/f86f0b41-efee-46d7-b0c9-491dfadcf91d

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Theorems.hex_df.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_cartanB_eq
import Theorems.hex_5f.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_isCartan_cartanB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
theorem _root_.solution {p q : ℕ} (g : UpqT p q) (B : Matrix (Fin p) (Fin q) ℂ) :
    IsCartan g B ↔ cartanB g = B :=
  ⟨cartanB_eq, fun h => h ▸ isCartan_cartanB g⟩
end GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
