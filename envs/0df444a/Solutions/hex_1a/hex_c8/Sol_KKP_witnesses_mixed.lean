-- Prove2me | solution 1 for KKP.witnesses_mixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:14.37516+00:00
-- url     : https://prove2.me/submissions/58fc0db5-2add-4724-ae32-b17ec674ed3a

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_1a.hex_09.Thm_KKP_adjacency_witnessV
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s = 3 * (s : ℝ) := by
  simp [dotProduct, adjacency_witnessV s hs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, witnessU, Fin.sum_univ_succ, sum_zero_coordinate s hs]
end KKP
