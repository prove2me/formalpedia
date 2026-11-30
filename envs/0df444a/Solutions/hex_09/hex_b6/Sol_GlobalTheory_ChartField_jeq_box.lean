-- Prove2me | solution 1 for GlobalTheory.ChartField.jeq_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:36:35.998734+00:00
-- url     : https://prove2.me/submissions/b4d3a86b-6c59-4851-8072-15d809539be7

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NabValNTransport
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_ChartField_boxSer_eq
import Theorems.hex_f9.hex_9a.Thm_GlobalTheory_ChartField_jeq_prod
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_ChartField_sb_one
import Theorems.hex_5c.hex_f6.Thm_GlobalTheory_ChartField_sb_sb_one
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChartCmp_JEq_refl
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_75.Thm_GlobalTheory_FrameBiextId_ac_val
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_a0.hex_e2.Thm_GlobalTheory_FrameBiextId_gen_val
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_FrameRatioAdj_ac_ac
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_33.hex_36.Thm_GlobalTheory_T_mvPowerSeriesJetEq_calculus
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
open GlobalTheory.ChartCmp GlobalTheory.ChartVal GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartField
variable {k : Type} [CommRing k] {d n : ℕ}
namespace GlobalTheory.ChartField
theorem _root_.solution {m q : ℕ} (Φ Ψ A : Q k d 1) (hΦΨ : ac Φ Ψ = gen 0) (ε : PS k 2 d) (f f' : Fin n → PS k 1 d)
    (h : ∀ b, JEq m (ev ![Φ.1] (f b)) (f' b * ev (n := 1) ![pt k d 0, comp1 A.1 (pt k d 0)] ε ^ q)) :
    JEq m (GlobalTheory.PowGerm.boxSer f) (ev (n := n) (fun b => comp1 Ψ.1 (pt k (n := n) d b))
      (GlobalTheory.PowGerm.boxSer f' * ∏ b : Fin n, (ev ![pt k (n := n) d b, comp1 A.1 (pt k (n := n) d b)] ε) ^ q)) := by
  have e1 : ∀ g : PS k n d, ev (n := n) (fun b => comp1 Ψ.1 (pt k (n := n) d b)) g =
      sb (fun b => ac Ψ (gen b : Q k d n)) g := fun g => by
    rw [sb_apply]; simp only [ac_val, gen_val]
  have e2 : ∀ b : Fin n, ev ![pt k (n := n) d b, comp1 A.1 (pt k (n := n) d b)] ε =
      sb ![(gen b : Q k d n)] (ev (n := 1) ![pt k d 0, comp1 A.1 (pt k d 0)] ε) := fun b => by
    rw [← gen_val, ← gen_val, ← ac_val, ← ac_val, ← formalSeriesValueAtTwoPoints_eq_ev, ← formalSeriesValueAtTwoPoints_eq_ev, formalPointSubstitutionSeries_valueAtTwoPoints, sq_ac, sq_gen]
    rfl
  rw [e1, boxSer_eq, boxSer_eq, ← Finset.prod_mul_distrib, map_prod]
  refine jeq_prod _ fun b => ?_
  rw [e2, ← map_pow, ← map_mul, sb_sb_one, sq_gen]
  have e3 : sb ![(gen b : Q k d n)] (f b) = sb ![ac Ψ (gen b : Q k d n)] (ev ![Φ.1] (f b)) := by
    rw [← sb_one, sb_sb_one]
    change _ = sb ![ac Φ (ac Ψ (gen b))] (f b)
    rw [← FrameRatioAdj.ac_ac, hΦΨ]
    exact congrArg (fun u => sb ![u] (f b)) (sq_gen ![gen b] 0).symm
  rw [e3, sb_apply, sb_apply]
  exact (GlobalTheory.T.mvPowerSeriesJetEq_calculus k m).2.2.2.1 d 1 n _ _ _ _ (fun i j => (_ : Q k d n).2 j) (fun i j => (_ : Q k d n).2 j)
    (fun _ _ => JEq.refl _ _) (h b)
end GlobalTheory.ChartField
