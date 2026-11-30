-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.cellM_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:53:59.433861+00:00
-- url     : https://prove2.me/submissions/d0ba96b1-ff9d-4e89-bbe0-b7ce93da2556

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_96.hex_9f.Thm_GlobalTheory_Reg_CellChart_cellM_apply
import Theorems.hex_3c.hex_c0.Thm_GlobalTheory_Reg_CellChart_cellM_shape
import Theorems.hex_f6.hex_b9.Thm_GlobalTheory_cell_coordinates_exists_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
variable {T S : Type} [CommRing S] {r : T → ℕ}
variable (σ : ∀ τ, Equiv.Perm (Fin (r τ))) (x : (Σ τ : T, {p : Fin (r τ) × Fin (r τ) // p.1 < p.2}) → S)
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (x' : (Σ τ : T, {p : Fin (r τ) × Fin (r τ) // p.1 < p.2}) → S)
    (b : ∀ τ, Matrix (Fin (r τ)) (Fin (r τ)) S) (hb : ∀ τ, (b τ).BlockTriangular id ∧ ∀ i, IsUnit (b τ i i))
    (h : ∀ τ, cellM σ x τ * b τ = cellM σ x' τ) : x = x' := by
  funext ⟨τ, ⟨i, j⟩, hij⟩
  have e := ((cell_coordinates_exists_unique S _ _ (σ τ).toEmbedding (b τ)).2 _ _ (b τ) 1 (cellM_shape σ x τ)
    (cellM_shape σ x' τ) (hb τ).1 Matrix.blockTriangular_one (hb τ).2 (by rw [h, Matrix.mul_one])).1
  have e' := congrFun (congrFun e (σ τ j)) i
  rw [cellM_apply, cellM_apply] at e'
  have hij' : i < j := hij
  simpa [lowM, hij'] using e'
end GlobalTheory.Reg.CellChart
