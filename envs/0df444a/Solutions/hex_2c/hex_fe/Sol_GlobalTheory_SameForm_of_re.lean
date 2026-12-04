-- Prove2me | solution 1 for GlobalTheory.SameForm.of_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:59:51.954476+00:00
-- url     : https://prove2.me/submissions/1d23e551-03a2-45c9-ae9e-6ccc85e6c2cf

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_AnForm_A_hessC_add_re_analytic
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
open FinChart
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {P Q T : LocPot X}
open GlobalTheory.SameForm
namespace GlobalTheory.SameForm
theorem _root_.solution (hQ : IsPotential A Q) (h : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ G : X → ℂ,
    A.HoloOn W G ∧ ∀ z ∈ W, P.φ x z = Q.φ x z + (G z).re) : SameForm A P Q := fun j y hy => by
  obtain ⟨W, hW, hx, G, hG, h⟩ := h ((A.chart j).symm y)
  refine (hessCGerm _ _ _ ?_).trans (ReciprocityTheory.AnForm.A.hessC_add_re_analytic _ _ _
    (potSmoothAt A Q hQ _ j ⟨hy, Q.mem_U _⟩) (hG j y ⟨hy, hx⟩))
  exact eventually_of_mem (((A.chart j).isOpen_inter_preimage_symm hW).mem_nhds ⟨hy, hx⟩)
    fun w hw => h _ hw.2
end GlobalTheory.SameForm
