-- Prove2me | solution 1 for GlobalTheory.Weight.IsSmooth.sameForm_ofIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:16:18.360814+00:00
-- url     : https://prove2.me/submissions/d6c427e0-a5b0-4004-bdfb-a17146ddfb30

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
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_Weight_sameForm_of_re
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_2f.hex_ae.Thm_P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight
open AnRead
variable {R : AnRead p σ D} {A : FinHolAtlas D (CxPts p σ)} {B B' : LB Y}
variable {φ : Weight p σ B}
namespace GlobalTheory.Weight
namespace IsSmooth
theorem _root_.solution (h : φ.IsSmooth R) (hA : IsAlgAtlas A) (hB' : B'.IsLB)
    (w : LB.Iso B B') (hw : w.IsGen) : SameForm A (φ.ofIso hB' w hw).locPot φ.locPot :=
  sameForm_of_re (R := R) _ hA (h.isPotential hA) fun x => by
    have ha := mem_pick hB' x
    have hb := mem_pick φ.isLB x
    obtain ⟨W, hW, hx, hs, G, hG, e⟩ :=
      (R.holoOn_ev _ (w.s (pick hB' x, pick φ.isLB x)).val).exists_log (isOpen_ptsIn _)
        (mem_ptsIn_inf.2 ⟨ha, hb⟩) (ev_iso_ne_zero w hb ha)
    refine ⟨_, ha, W, hW, hx, G, hG, fun z hz => ?_⟩
    rw [Weight.ofIso, ofPairs_φ (mem_ptsIn_inf.1 (hs hz)).1 (mem_ptsIn_inf.1 (hs hz)).2, e z hz,
      locPot_φ, Real.log_pow]
    push_cast
    ring
end IsSmooth
end GlobalTheory.Weight
