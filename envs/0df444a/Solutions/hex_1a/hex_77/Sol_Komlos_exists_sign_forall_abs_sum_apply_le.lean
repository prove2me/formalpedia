-- Prove2me | solution 1 for Komlos.exists_sign_forall_abs_sum_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:11:53.867928+00:00
-- url     : https://prove2.me/submissions/4142c435-b0d9-4968-a4e4-5186983f09d9

import Definitions.hex_5c.hex_17.Def_Komlos
import Definitions.hex_45.hex_65.Def_Komlos_Solution
import Theorems.hex_25.hex_70.Thm_Komlos_exists_isColouring_forall_abs_sum_apply_le


set_option autoImplicit true
open Hypergraph
open Komlos
namespace Komlos
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, |(∑ i, ε i • v i) k| ≤ 36 :=
  exists_isColouring_forall_abs_sum_apply_le v hv
end Komlos
