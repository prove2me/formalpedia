-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.N.normalize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:15.274751+00:00
-- url     : https://prove2.me/submissions/86cf50af-a09a-49bd-ac37-8f5947c2bb5f

import Definitions.hex_02.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PartialDerivativeAlgebra
import Definitions.hex_2a.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ExistsNeZeroInFrameW1ColumnI0
import Theorems.hex_36.hex_75.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_N_fix_of_col
import Theorems.hex_df.hex_15.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_N_exists_ne_zero_inFrame_w1_column_i0
import Theorems.hex_57.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_N_nCond_of_E
import Theorems.hex_dc.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_N_exists_E
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_31.hex_63.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_incM_mul__8fe447301b7c
import Theorems.hex_94.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_mul__723c414932d5
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map
import Theorems.hex_31.hex_27.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_form_E
import Theorems.hex_b4.hex_a4.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_mem_stabiliser_iff_frame_lower_block
import Theorems.hex_87.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_fromBlocks
import Theorems.hex_9d.hex_23.Thm_PositivityTheory_SiegelWeilFormula_Afc_levi_ex
import Theorems.hex_90.hex_8b.Thm_PositivityTheory_SiegelWeilFormula_Afc_rat_frame
import Theorems.hex_62.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_kfour_incM_nM
import Theorems.hex_9a.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_kfour_sigma_sigma_of_good
import Theorems.hex_43.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_kunf_mem_nA_iff
import Theorems.hex_4b.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_kunf_mem_stabiliser_iff_frame_lower_block
import Theorems.hex_6a.hex_89.Thm_PositivityTheory_SiegelWeilFormula_kunf_rat_frame
import Theorems.hex_2f.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_kunf_rat_of_inFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
open PositivityTheory.SiegelWeilFormula.Act.C6.N
namespace PositivityTheory.SiegelWeilFormula.Act.C6.N
theorem _root_.solution (h : Hyp L nb uM nb' w₁ cM δ) {γ : d.G} (hγ : γ ∈ rat2 σ d.Y) (hn : ¬ LagrangianCondition L γ) :
    ∃ p ∈ par2 σ d.Y, p ∈ rat2 σ d.Y ∧ Fix L (w₁⁻¹ * (p * γ)) := by
  have hσ := kfour.sigma_sigma_of_good d.ok.good
  obtain ⟨⟨ε, hε⟩, -⟩ := d.ok.frame
  obtain ⟨G0, hG0⟩ := Afc.rat_frame (b := d.b) γ hγ
  have hform := Bq.form_E hε γ hG0
  obtain ⟨b₀, hb₀, hw1⟩ := exists_ne_zero_inFrame_w1_column_i0 h
  have hy : (fun k => G0 (Sum.inr k) (Sum.inl L.i₀)) ≠ 0 := by
    intro h0
    apply hn
    intro i
    rw [hG0]
    show inclR (F := F) (AF F) (G0 (Sum.inr i) (Sum.inl L.i₀)) = 0
    rw [congrFun h0 i, Pi.zero_apply, map_zero]
  obtain ⟨A, β0, hβ, hcol⟩ := exists_E L.i₀ hσ ε hform hb₀ hy
  obtain ⟨pm, hpmr, hpm⟩ := Afc.levi_ex hσ d.ok.frame A
  have hpmP : pm ∈ par2 σ d.Y :=
    (ComplexParameterFamilyContinuity.mem_stabiliser_iff_frame_lower_block d.ok.frame pm).2 (by rw [hpm, Matrix.toBlocks_fromBlocks₂₁])
  have hβA : incM F β0 ∈ nA σ d.Y d.b := (kfour.mem_nA_iff hσ hε _).2 (nCond_of_E ε hβ)
  set pn := nb ⟨incM F β0, hβA⟩ with hpn_def
  have hpn : inFrame d.b pn = Matrix.fromBlocks 1 (incM F β0) 0 1 := h.nb _
  have hpnP : pn ∈ par2 σ d.Y :=
    (ComplexParameterFamilyContinuity.mem_stabiliser_iff_frame_lower_block d.ok.frame pn).2 (by rw [hpn, Matrix.toBlocks_fromBlocks₂₁])
  have hpnr : pn ∈ rat2 σ d.Y :=
    kunf.rat_of_inFrame (M := Matrix.fromBlocks 1 β0 0 1) (by rw [hpn, kfour.incM_nM]; rfl)
  refine ⟨pn * pm, mul_mem hpnP hpmP, mul_mem hpnr hpmr, fix_of_col fun r => ?_⟩
  have hF : inFrame d.b (pn * pm * γ) =
      incM F (Matrix.fromBlocks 1 β0 0 1 * Matrix.fromBlocks A.1 0 0 (((A⁻¹).1)ᵀ.map σ) * G0) := by
    rw [GlobalTheory.EisBL.DoubledParabolic.inFrame_mul, GlobalTheory.EisBL.DoubledParabolic.inFrame_mul, hpn, hpm, hG0, kfour.incM_mul', kfour.incM_mul',
      kfour.incM_nM, Afc.incM_fromBlocks, kfour.incM_zero]
    rfl
  rw [hF, hw1 r]
  show inclR (F := F) (AF F) _ = _
  rw [hcol r]
end PositivityTheory.SiegelWeilFormula.Act.C6.N
