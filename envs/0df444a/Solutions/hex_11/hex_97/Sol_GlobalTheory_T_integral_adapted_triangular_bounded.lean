-- Prove2me | solution 1 for GlobalTheory.T.integral_adapted_triangular_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:22:12.661085+00:00
-- url     : https://prove2.me/submissions/9d9e93ca-8679-438c-8919-94e16ffc47c8

import Mathlib
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocalStatement
import Theorems.hex_70.hex_d3.Thm_GlobalTheory_LieFilt_IntForm_norm_mul_le_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [NormedField K] [IsUltrametricDist K] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
    (P : Matrix (Fin g) κ K) (w : κ ≃ Fin g), IntAdapted bl P → (∀ k : ℕ, ‖minor bl w k P‖ = 1) →
    ∀ Q : Matrix κ κ K, BlockUni bl Q → (∀ z z', bl z < bl z' → (P * Q) (w z) z' = 0) → ∀ b z, ‖(P * Q) b z‖ ≤ 1 := by
  first | exact @GlobalTheory.LieFilt.IntForm.norm_mul_le_one | exact GlobalTheory.LieFilt.IntForm.norm_mul_le_one | (intros; apply GlobalTheory.LieFilt.IntForm.norm_mul_le_one <;> assumption)
end _root_.GlobalTheory.T
