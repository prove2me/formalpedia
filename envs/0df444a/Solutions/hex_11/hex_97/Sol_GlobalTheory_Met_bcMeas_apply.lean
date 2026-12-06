-- Prove2me | solution 1 for GlobalTheory.Met.bcMeas_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:35.421536+00:00
-- url     : https://prove2.me/submissions/082c8c3e-ed58-41a0-86eb-07d9503c0a50

import Mathlib
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Theorems.hex_39.hex_9c.Thm_GlobalTheory_Met_bcDens_trans
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_AlgChart_holo_trans
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
variable (h) (c c' : AlgChart p σ 1)
variable {h}
namespace GlobalTheory.Met
theorem _root_.solution [SecondCountableTopology (CxPts p σ)] (H : h.IsCInf) {T : Set (CxPts p σ)}
    (hT : MeasurableSet T) (hc : T ⊆ c.e.source) : h.bcMeas hS h₁ h₃ T =
      ∫⁻ v in c.e '' T, ENNReal.ofReal (h.bcDens hS h₁ h₃ c (c.e.symm v)) := by
  rw [bcMeas, ChartGlue.glueMeas_apply _ _ (fun c c' => c.holo_trans c') (fun c c' y hy hy' => by
    rw [bcDens_trans hS h₁ h₃ c c' H hy hy', ENNReal.ofReal_mul (sq_nonneg _)]) c hT hc,
    ChartGlue.chartMeas_apply_of_subset _ _ hT hc]
end GlobalTheory.Met
