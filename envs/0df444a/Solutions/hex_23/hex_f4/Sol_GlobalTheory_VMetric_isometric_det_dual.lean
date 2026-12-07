-- Prove2me | solution 1 for GlobalTheory.VMetric.isometric_det_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:11:44.840708+00:00
-- url     : https://prove2.me/submissions/ea23a56e-0b81-4eed-8b35-aa94a836a864

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_9e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualMetricIsometric
import Theorems.hex_84.hex_ab.Thm_GlobalTheory_VMetric_log_det_dualGram
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_19.hex_af.Thm_GlobalTheory_VB_IsFrame_detUnit_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.VMetric
namespace GlobalTheory.VMetric
theorem _root_.solution (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (E : X.Modules)
    (r : ℕ) (h : VMetric p E r) (H : h.IsCInf) : (det H.dual).Isometric (det H).dual := by
  refine HermLB.Isometric.symm (HermLB.isometric_of_chart (L := (det H).dual) (M := det H.dual)
    (fun c : Chart E r => c.dual) (fun _ => le_rfl) (fun x c c' _ _ => ?_) fun σ c y hy => ?_)
  · exact congrArg (gm (𝟙 X) x _) (IsFrame.detUnit_dual c.isFrame c'.isFrame _ _).symm
  · change -Real.log ((h.met σ).dual.G c.dual y).det.re = -(-Real.log ((h.met σ).G c y).det.re)
    rw [(h.met σ).dual_G c hy, log_det_dualGram ((h.met σ).posDef c y hy)]
end GlobalTheory.VMetric
