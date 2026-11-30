-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.LPSQuotientTanner.lpsHorizontalSubsystem_blocklength_eq_edge_add_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:41:34.202264+00:00
-- url     : https://prove2.me/submissions/f8ede81b-0e23-4b64-a26c-bb9849c2ec85

import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_3d.hex_88.Def_QEC_Coding_BalancedProduct_CyclicLocality
import Definitions.hex_02.hex_47.Def_QEC_Coding_BalancedProduct_FreeOrbitCoordinates
import Definitions.hex_0a.hex_24.Def_QEC_Coding_BalancedProduct_LPSTannerExpansion
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_06.hex_46.Def_QEC_Coding_BalancedProduct_LPSQuotientTanner
import Theorems.hex_c6.hex_73.Thm_QEC_Coding_BalancedProduct_LPSQuotientTanner_card_edge401_eq_cyclic_mul_edgeOrbit
import Theorems.hex_22.hex_e5.Thm_QEC_Coding_BalancedProduct_LPSQuotientTanner_card_check401_eq_cyclic_mul_checkOrbit
import Theorems.hex_a7.hex_56.Thm_QEC_Coding_BalancedProduct_Cyclic_card_qubitIndex
import Theorems.hex_10.hex_0d.Thm_QEC_Coding_FiberBundle_card_qubitIndex
import Theorems.hex_13.hex_d8.Thm_QEC_Coding_LiftedProduct_card_qubitIndex


set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSQuotientTanner
open Classical
open QEC.Coding
open QEC.Coding.BalancedProduct
open Cyclic FreeOrbitCoordinates LPSTanner LPSArithmetic LPSGraph
open PKDistance
namespace QEC.Coding.BalancedProduct.LPSQuotientTanner
theorem _root_.solution
    (q : ℕ) [Fact q.Prime]
    (hq : legendreSym q 401 = -1) :
    Fintype.card
        (LiftedProduct.QubitIndex
          (CheckOrbit401 q) (EdgeOrbit401 q hq) Unit Unit (CyclicGroup q)) =
      Fintype.card (Edge401 q hq) + Fintype.card (Check401 q) := by
  letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [Cyclic.card_qubitIndex, Nat.mul_add,
    ← card_edge401_eq_cyclic_mul_edgeOrbit q hq,
    ← card_check401_eq_cyclic_mul_checkOrbit q]
end QEC.Coding.BalancedProduct.LPSQuotientTanner
