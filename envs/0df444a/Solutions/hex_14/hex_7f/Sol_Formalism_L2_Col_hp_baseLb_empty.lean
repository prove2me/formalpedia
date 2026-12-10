-- Prove2me | solution 1 for Formalism.L2.Col.hp_baseLb_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:48:36.976492+00:00
-- url     : https://prove2.me/submissions/091e699b-7261-4ef9-b903-66b82fbcf5d6

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Theorems.hex_9d.hex_99.Thm_Formalism_L2_Col_hp_basePi_one
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq
import Theorems.hex_e3.hex_31.Thm_Formalism_L2_Col_rll_baseLb_le
import Theorems.hex_75.hex_9c.Thm_Formalism_L2_Col_rll_mem_dLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] :
    baseLb E n (∅ : Finset (Pl E)) = stdLat E n := by
  refine le_antisymm (rll_baseLb_le n ∅) fun x hx => ?_
  rw [rll_baseLb_eq n (hp_basePi_one E), rll_mem_dLat]
  rw [mem_stdLat] at hx
  refine ⟨fun i _ => hx i, ?_⟩
  rw [map_one, inv_one, one_mul]
  exact hx _
end Formalism.L2.Col
