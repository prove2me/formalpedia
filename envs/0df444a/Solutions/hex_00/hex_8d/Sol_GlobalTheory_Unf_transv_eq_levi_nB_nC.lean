-- Prove2me | solution 1 for GlobalTheory.Unf.transv_eq_levi_nB_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:44.030219+00:00
-- url     : https://prove2.me/submissions/b09f07cb-24eb-44f0-997b-1fc8ee2eb41c

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryTransvectionEqLeviUnipotentProduct
import Theorems.hex_e5.hex_4d.Thm_GlobalTheory_Unf_TransvDec_colM_mulVec
import Theorems.hex_c9.hex_c0.Thm_GlobalTheory_Unf_TransvDec_form_eq
import Theorems.hex_7d.hex_44.Thm_GlobalTheory_Unf_TransvDec_mt_transv
import Theorems.hex_0d.hex_f8.Thm_GlobalTheory_Unf_TransvDec_det_unip
import Theorems.hex_83.hex_db.Thm_GlobalTheory_Unf_TransvDec_qS_skewPart
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_Unf_TransvDec_eq_levi_nB_nC
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction TransvDec
namespace GlobalTheory.Unf
theorem _root_.solution : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (a : Fin ρ → AE D) (v : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.VA S), GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.vecX d a) v = 0 → ∀ u : GA D S, GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv S (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.vecX d a) v u → ∃ (m : GL (Fin ρ) (AE D)) (b : Mx D ρ S₀.rank) (c : skewA D ρ), u = d.levi m * d.nB b * d.nC c ∧ Matrix.GeneralLinearGroup.det m = 1 ∧ ∀ (T : HSp D) (x : Mx D T.rank ρ), x *ᵥ a = 0 → x ⬝ m.1 = x ∧ x ⬝ b = 0 ∧ d.qS T c x = 0 := by
  intro D S S₀ ρ d a v hv u hu
  have hw : colM (vecX d a) = d.jX ⬝ colM a := colM_mulVec _ _
  have h : adj (d.pY ⬝ colM v) ⬝ colM a = 0 := by
    rw [form_eq, hw] at hv
    rw [d.pY_eq, adj_mul, adj_mul, adj_adj, adj_gA, Matrix.mul_assoc, Matrix.mul_assoc]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact hv
  have hm := mt_transv hu
  rw [hw] at hm
  refine ⟨_, _, _, eq_levi_nB_nC d (colM a) (colM v) h u hm, det_unip _ _ h, fun T x hx => ?_⟩
  have hx' : x ⬝ colM a = 0 := by
    rw [← colM_mulVec, hx]; rfl
  refine ⟨?_, ?_, qS_skewPart d _ _ _ T x hx'⟩
  · change x ⬝ (1 + colM a ⬝ adj (d.pY ⬝ colM v)) = x
    rw [Matrix.mul_add, Matrix.mul_one, cancel₂ hx', Matrix.zero_mul, add_zero]
  · rw [cancel₂ hx', Matrix.zero_mul]
end GlobalTheory.Unf
