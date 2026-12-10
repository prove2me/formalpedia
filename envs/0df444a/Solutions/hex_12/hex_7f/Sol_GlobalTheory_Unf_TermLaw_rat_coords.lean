-- Prove2me | solution 1 for GlobalTheory.Unf.TermLaw.rat_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T04:49:17.049424+00:00
-- url     : https://prove2.me/submissions/b4651d96-edfc-4e3a-aef7-c662585733ac

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_7d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProofStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsViaGramMatricesStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRational
import Theorems.hex_d3.hex_b3.Thm_GlobalTheory_Unf_TermLaw_blocks_flag
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_AdjLawPf_mt_inv_mul
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_69.hex_50.Thm_GlobalTheory_MixModel_ratMx_adj
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_4f.hex_a6.Thm_GlobalTheory_MixModel_ratMx_smul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.TermLaw
variable {D : D7}
set_option maxHeartbeats 2000000
namespace GlobalTheory.Unf.TermLaw
theorem _root_.solution {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (u : GL (Fin ρ) (AE D)) (b : Mx D ρ V₀.rank)
    (c : skewA D ρ) (hγ : d.levi u * (d.nB b * d.nC c) ∈ GQ V) :
    u.1 ∈ ratMx D ρ ρ ∧ u.1 ⬝ b ∈ ratMx D ρ V₀.rank ∧ c.1 ∈ ratMx D ρ ρ := by
  set γ := d.levi u * (d.nB b * d.nC c) with hγdef
  obtain ⟨hX, h0, hY⟩ := blocks_flag d u b c
  rw [← hγdef] at hX h0 hY
  have hM : mt V γ ∈ ratMx D V.rank V.rank := (mem_GQ_iff V γ).1 hγ
  have hMi : mt V γ⁻¹ ∈ ratMx D V.rank V.rank := (mem_GQ_iff V γ⁻¹).1 (inv_mem hγ)
  have hpX : d.pX ∈ ratMx D ρ V.rank := rat_mem _
  have hjX : d.jX ∈ ratMx D V.rank ρ := rat_mem _
  have hj0 : d.j0 ∈ ratMx D V.rank V₀.rank := rat_mem _
  have hjY : d.jY ∈ ratMx D V.rank ρ := rat_mem _
  have hu : u.1 ∈ ratMx D ρ ρ := by
    have e : d.pX ⬝ (mt V γ ⬝ d.jX) = u.1 := by rw [hX, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul]
    rw [← e]; exact ratMx_mul hpX (ratMx_mul hM hjX)
  have hui : (u⁻¹).1 ∈ ratMx D ρ ρ := by
    have e1 : mt V γ⁻¹ ⬝ d.jX = d.jX ⬝ (u⁻¹).1 := by
      calc mt V γ⁻¹ ⬝ d.jX = mt V γ⁻¹ ⬝ (d.jX ⬝ u.1) ⬝ (u⁻¹).1 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = d.jX ⬝ (u⁻¹).1 := by rw [← hX, ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
    have e : d.pX ⬝ (mt V γ⁻¹ ⬝ d.jX) = (u⁻¹).1 := by rw [e1, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul]
    rw [← e]; exact ratMx_mul hpX (ratMx_mul hMi hjX)
  have hub : u.1 ⬝ b ∈ ratMx D ρ V₀.rank := by rw [← h0]; exact ratMx_mul hpX (ratMx_mul hM hj0)
  have hb : b ∈ ratMx D ρ V₀.rank := by
    have e : (u⁻¹).1 ⬝ (u.1 ⬝ b) = b := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [← e]; exact ratMx_mul hui hub
  have hc : c.1 ∈ ratMx D ρ ρ := by
    have e : c.1 = (u⁻¹).1 ⬝ (d.pX ⬝ (mt V γ ⬝ d.jY)) + half D • (b ⬝ plus V₀ b) := by
      have h2 : (u⁻¹).1 ⬝ (u.1 ⬝ (c.1 - half D • (b ⬝ plus V₀ b))) = c.1 - half D • (b ⬝ plus V₀ b) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [hY, h2, sub_add_cancel]
    have hplus : plus V₀ b ∈ ratMx D V₀.rank ρ := by
      show giA V₀ ⬝ adj b ∈ ratMx D V₀.rank ρ
      exact ratMx_mul (rat_mem (V₀.gram⁻¹)) (ratMx_adj hb)
    rw [e]
    refine add_mem (ratMx_mul hui (ratMx_mul hpX (ratMx_mul hM hjY))) ?_
    show incA D (1 / 2) • (b ⬝ plus V₀ b) ∈ ratMx D ρ ρ
    exact ratMx_smul (1 / 2) (ratMx_mul hb hplus)
  exact ⟨hu, hub, hc⟩
end GlobalTheory.Unf.TermLaw
