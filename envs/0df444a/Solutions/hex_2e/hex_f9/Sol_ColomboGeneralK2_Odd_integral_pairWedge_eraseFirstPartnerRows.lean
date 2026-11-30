-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integral_pairWedge_eraseFirstPartnerRows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:08.492146+00:00
-- url     : https://prove2.me/submissions/c1faeae5-e979-40a7-911d-56f9c124ac51

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat}
    (Z : X → Fin (2 * (n + 1)) → Fin 2 → Real)
    (k : Fin (2 * n + 1)) :
    (fun i j ↦ ∫ x, pairWedge (eraseFirstPartnerRows Z k) x i j ∂mu) =
      Matrix.submatrix
        ((fun i j ↦ ∫ x, pairWedge Z x i j ∂mu) :
          Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real)
        (fun i ↦ Fin.succ (k.succAbove i))
        (fun j ↦ Fin.succ (k.succAbove j)) := by
  rfl
end ColomboGeneralK2.Odd
