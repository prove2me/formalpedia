-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.partial_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:58:33.122712+00:00
-- url     : https://prove2.me/submissions/ddbfd31c-fc4c-43a5-a86b-8f33ce7527b1

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_13.Thm_GlobalTheory_CompanionTheory_SW_TailCut_tprod_tail_cut
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_42.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_tendsto_tprod_compl_one_73c966d3ffd5
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula
theorem _root_.solution {ι : Type} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (hx : Summable (fun v => |x v - 1|)) :
    Tendsto (fun S' : Finset ι => ∏ v ∈ (S ∪ S') \ S, x v) atTop
      (𝓝 (∏' v : {v // v ∉ S}, x v.1)) := by
  have hU : Tendsto (fun S' : Finset ι => S ∪ S') atTop atTop :=
    tendsto_atTop_mono (fun S' => Finset.subset_union_right) tendsto_id
  have tails : Tendsto (fun S' : Finset ι => ∏' v : {v // v ∉ S ∪ S'}, x v.1) atTop (𝓝 1) :=
    (GlobalTheory.CompanionTheory.Hypotheses₂.OneV.TailProduct.tendsto_tprod_compl_one x hx).comp hU
  have hdiv := (tendsto_const_nhds (x := ∏' v : {v // v ∉ S}, x v.1)).div tails one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [tails.eventually_ne one_ne_zero] with S' hne
  show (∏' v : {v // v ∉ S}, x v.1) / (∏' v : {v // v ∉ S ∪ S'}, x v.1) = _
  rw [GlobalTheory.CompanionTheory.SW.TailCut.tprod_tail_cut ι x S (S ∪ S') hx Finset.subset_union_left,
    mul_div_assoc, div_self hne, mul_one]
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula
