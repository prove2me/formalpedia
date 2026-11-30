-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_bounds.Btw.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:57.456637+00:00
-- url     : https://prove2.me/submissions/61373145-ba0f-420f-9473-79134a6093b9

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
import Theorems.hex_b0.hex_c6.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_inv_anti
import Theorems.hex_65.hex_f6.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_scal_posDef
import Theorems.hex_68.hex_bc.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_scal_inv
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
namespace PositivityTheory.Xgp.c_bm_exists_bounds
namespace Btw
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {X : Matrix m m ℂ} (h : Btw a b X) : Btw b⁻¹ a⁻¹ X⁻¹ := by
  obtain ⟨hX, h1, h2⟩ := h
  refine ⟨hX.inv, ?_, ?_⟩
  · have := inv_anti hX (scal_posDef (m := m) hb) h2
    rwa [scal_inv hb] at this
  · have := inv_anti (scal_posDef (m := m) ha) hX h1
    rwa [scal_inv ha] at this
end Btw
end PositivityTheory.Xgp.c_bm_exists_bounds
