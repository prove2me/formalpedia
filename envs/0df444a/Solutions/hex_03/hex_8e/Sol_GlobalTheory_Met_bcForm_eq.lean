-- Prove2me | solution 1 for GlobalTheory.Met.bcForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:57.806291+00:00
-- url     : https://prove2.me/submissions/69699dfa-f2e7-443a-8869-126b23eaca2f

import Mathlib
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_HermFrame_extTrace_congr
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_HermFrame_extTrace_chg
import Theorems.hex_0d.hex_6b.Thm_GlobalTheory_Met_eventually_posDef
import Theorems.hex_ec.hex_07.Thm_GlobalTheory_AlgChart_differentiableAt_ev
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_12.hex_35.Thm_GlobalTheory_CxPts_MInfAt_mContDiffAt
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.VBExt (AdaptedChart)
open ReciprocityTheory.L2DbarEstimates (V)
open MeasureTheory
open scoped ContDiff ComplexOrder ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ σ' : k →+* ℂ}
open GlobalTheory.Met
variable {S : ShortComplex X.Modules} {r s : ℕ} (h : Met p σ S.X₂ (r + s)) (hS : S.ShortExact)
  (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) {y : CxPts p σ} (a a' : AdaptedChart S r s)
  {D : ℕ} (c c' : AlgChart p σ D)
variable {h}
include hS
namespace GlobalTheory.Met
theorem _root_.solution (H : h.IsCInf) (hy : y ∈ c.e.source) (ha : y ∈ ptsIn p σ a.U)
    (ha' : y ∈ ptsIn p σ a'.U) : h.bcForm a' c y = h.bcForm a c y := by
  have hm := (ChartGlue.isOpen_over c.e (isOpen_ptsIn (a.U ⊓ a'.U))).mem_nhds
    (ChartGlue.mem_over c.e hy (mem_ptsIn_inf.2 ⟨ha, ha'⟩))
  have hA : MInfAt (a.tr p σ hS a') y := fun i j => (a.mid hS).vInfAt_crd _ ha' ha _
  rw [bcForm, extTrace_congr (K' := fun v => chg (a.tr p σ hS a' (c.e.symm v))
    (h.gram a.frame (c.e.symm v))) (eventually_of_mem hm fun v hv =>
      h.gram_frame_trans hS a a' (mem_ptsIn_inf.1 hv.2).1 (mem_ptsIn_inf.1 hv.2).2)]
  refine extTrace_chg (((H.gram _ ha).mContDiffAt c hy).of_le (by norm_cast))
    (h.eventually_posDef hS a c hy ha) ((hA.mContDiffAt c hy).of_le (by norm_cast)) ?_
    (fun η => Matrix.ext fun i j => ?_) (eventually_of_mem hm fun v hv => ?_)
  · rw [c.e.left_inv hy, AdaptedChart.tr, det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).1 ((a.mid hS).isUnit_tr _ ha ha')
  · exact congr($(dbar_eq_zero (c.differentiableAt_ev _ hy (mem_ptsIn_inf.2 ⟨ha', ha⟩))) η)
  · rw [a.tr_eq hS a' (mem_ptsIn_inf.1 hv.2).1 (mem_ptsIn_inf.1 hv.2).2, toBlocks_fromBlocks₂₁]
end GlobalTheory.Met
