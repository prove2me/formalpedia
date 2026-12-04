-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:40:22.458485+00:00
-- url     : https://prove2.me/submissions/07d4d14d-c367-4c7a-9319-741a269f4cb7

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_ea.hex_e2.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cont_cur
import Theorems.hex_cf.hex_7e.Thm_PositivityTheory_KCo_bx_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {W : Set (Matrix m n k)} (hW : W ∈ 𝓝 (0 : Matrix m n k)) : ∃ c : k, c ≠ 0 ∧ (mb m n c : Set (Matrix m n k)) ⊆ W := by
  obtain ⟨c, hc, h⟩ := bx_small (S := m × n) ((cont_cur (k := k)).continuousAt.preimage_mem_nhds (x := 0) hW)
  exact ⟨c, hc, fun S hS => h (show (fun x : m × n => S x.1 x.2) ∈ bx (m × n) c from fun x => hS x.1 x.2)⟩
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
