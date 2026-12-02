-- Prove2me | solution 1 for KKP.witnessU_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:01:10.279193+00:00
-- url     : https://prove2.me/submissions/3bbcaaa7-7c69-40fa-aa7b-9b70ecd49d27

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_a2.hex_1a.Thm_KKP_adjacency_witnessU

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessU s = 6 * (s : ℝ) ^ 2 := by
  simp [dotProduct, adjacency_witnessU s hs, Fintype.sum_sum_type,
    witnessU, Fintype.card_prod]
  ring
end KKP
