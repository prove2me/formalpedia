-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.blockG_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:44.727156+00:00
-- url     : https://prove2.me/submissions/89728af2-ee06-48e1-bee8-3db707840292

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_ca.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixConjugationStatement
import Definitions.hex_e8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentreStatement
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_RefNorm
import Definitions.hex_6c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBlockpos
import Definitions.hex_dc.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsGram
import Definitions.hex_b0.hex_ba.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsHom
import Theorems.hex_10.hex_9c.Thm_PositivityTheory_Xgp_c_bm_exists_hom_blocks_mul
import Theorems.hex_0b.hex_27.Thm_PositivityTheory_Xgp_c_bm_exists_hom_omBlock_one
import Theorems.hex_15.hex_61.Thm_PositivityTheory_Xgp_c_bm_exists_hom_isBlockDiag_conjTranspose
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_e7.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_omBlock_blockG
import Theorems.hex_00.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_wBlock_blockG
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_ext_blocks
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_32.hex_e9.Thm_PositivityTheory_Xgp_t_c_bm_exists_blockpos
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_8f.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_blocks_mul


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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {R : Type} [CommRing R] {p q : ℕ}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution {Γ Γ' Rz Rz' : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hΓ : Γ.PosDef) (hΓ' : Γ'.PosDef)
    (bR : IsBlockDiag p Rz) (bR' : IsBlockDiag p Rz') (e : Rz' * Rz = 1)
    (eo : omBlock Γ' = (omBlock Rz')ᵀᴴ * omBlock Γ * (omBlock Rz')ᵀ)
    (ew : wBlock Γ' = (wBlock Rz)ᴴ * wBlock Γ * wBlock Rz) : blockG Γ' = Rzᴴ * blockG Γ * Rz := by
  have b := (PositivityTheory.Xgp.t_c_bm_exists_blockpos p q Γ hΓ).1
  have b' := (PositivityTheory.Xgp.t_c_bm_exists_blockpos p q Γ' hΓ').1
  have c := isBlockDiag_conjTranspose bR
  have e1 : (omBlock Rz')⁻¹ = omBlock Rz :=
    Matrix.inv_eq_right_inv (by rw [← (blocks_mul bR' bR).1, e, omBlock_one])
  refine b'.ext_blocks ((c.mul b).mul bR) ?_ ?_
  · rw [(blocks_mul (c.mul b) bR).1, (blocks_mul c b).1, omBlock_blockG, omBlock_blockG, eo, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev, e1]
    have : (omBlock Rz')ᵀᴴᵀ⁻¹ = omBlock Rzᴴ := by
      show ((omBlock Rz')ᴴ)⁻¹ = (omBlock Rz)ᴴ
      rw [← Matrix.conjTranspose_nonsing_inv, e1]
    rw [this]
  · rw [(blocks_mul (c.mul b) bR).2, (blocks_mul c b).2, wBlock_blockG, wBlock_blockG, ew]
    rfl
end PositivityTheory.Xgp.c_bm_exists_hom
