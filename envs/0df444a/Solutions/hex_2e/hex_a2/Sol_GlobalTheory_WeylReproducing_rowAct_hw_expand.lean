-- Prove2me | solution 1 for GlobalTheory.WeylReproducing.rowAct_hw_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:53.88285+00:00
-- url     : https://prove2.me/submissions/55ac0967-7885-47d5-824f-05ee681e9b1e

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_d5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentity
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_WeylReproducing_rowAct_leadMinor
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_WeylMinorDual_bidet_lead
import Theorems.hex_69.hex_00.Thm_GlobalTheory_WeylMinorDual_shapeDeg_colLen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylReproducing
open Formalism.GradedWeylDivisibility GlobalTheory.WeylMinorDual
namespace GlobalTheory.WeylReproducing
theorem _root_.solution (N : ℕ) (Y : YoungDiagram) (hY : Y.colLen 0 ≤ N) (x : Fin N × Fin N → ℚ) :
    rowAct ℚ (Matrix.of fun a s : Fin N => x (a, s)).transpose (hw ℚ le_rfl (fun r : Fin N => Y.rowLen r)) =
      ∑ J : GlobalTheory.WeylLatDualProof.IncreasingRowChoicePerColumn N Y, C (eval x (colProd ℚ N Y hY J)) * colProd ℚ N Y hY J := by
  have hwEq : hw ℚ le_rfl (fun r : Fin N => Y.rowLen r) =
      bideterminant ℚ (r := N) (n := N) (fun c : Fin (Y.rowLen 0) => Y.colLen c) (colLen_le hY)
        (fun c => Fin.castLE (colLen_le hY c)) := by
    rw [bidet_lead ℚ N (fun c : Fin (Y.rowLen 0) => Y.colLen c) (colLen_le hY) _ (fun c i => rfl), shapeDeg_colLen]
  rw [hwEq]
  unfold bideterminant
  rw [map_prod]
  simp_rw [rowAct_leadMinor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
  rfl
end GlobalTheory.WeylReproducing
