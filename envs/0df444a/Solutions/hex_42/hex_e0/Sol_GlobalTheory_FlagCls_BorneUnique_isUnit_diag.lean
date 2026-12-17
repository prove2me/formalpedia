-- Prove2me | solution 1 for GlobalTheory.FlagCls.BorneUnique.isUnit_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:15.462479+00:00
-- url     : https://prove2.me/submissions/ab89c17e-f9b9-4717-818d-34418e36fa3a

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_99.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangularStatement
import Definitions.hex_a4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyChernLimit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.BorneUnique
namespace GlobalTheory.FlagCls.BorneUnique
theorem _root_.solution {K : Type} [CommRing K] {r : ℕ} {S : Matrix (Fin r) (Fin r) K} (hS : IsUnit S.det)
    (hl : ∀ i j, i < j → S i j = 0) (i : Fin r) : IsUnit (S i i) := by
  have hb : S.BlockTriangular OrderDual.toDual := fun a b hab => hl a b hab
  rw [Matrix.det_of_lowerTriangular S hb] at hS
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => S j j) (Finset.mem_univ i)) hS
end GlobalTheory.FlagCls.BorneUnique
