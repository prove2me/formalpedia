-- Prove2me | solution 1 for GlobalTheory.TwistTop.Refines.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:04:40.15157+00:00
-- url     : https://prove2.me/submissions/4c897d21-0fa7-40fc-8b5e-a7023ea90223

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
namespace GlobalTheory.TwistTop
namespace Refines
theorem _root_.solution (h : Refines N L π s) {q : Y ⟶ Sp k} (f : Y ⟶ X) (hf : f ≫ p = q) :
    Refines (N.pull f hf) (L.pull f hf) (fun c a => π (c a)) s where
  le c y hy := mem_iInter.2 fun a => h.le _ (mem_iInter.1 hy a)
  g Z r z c c' hc hc' := (gm_pull_g _ f r z c c' hc hc').trans
    ((h.g Z (r ≫ f) z _ _ (mem_iInter.1 hc PUnit.unit) (mem_iInter.1 hc' PUnit.unit)).trans
      (gm_pull_g _ f r z (fun a => π (c a)) (fun a => π (c' a))
        (mem_iInter.2 fun a => h.le _ (mem_iInter.1 hc a))
        (mem_iInter.2 fun a => h.le _ (mem_iInter.1 hc' a))).symm)
  φ σ c y hy := ((N.φ σ).pull_φ f hf c y).trans ((h.φ σ _ _
    (mem_of_mem_linComb (m := fun _ => Points.PtsOver.map f hf _ y) (fun _ => rfl) hy PUnit.unit)).trans
      (congrArg (· + _) ((L.φ σ).pull_φ f hf (fun a => π (c a)) y).symm))
end Refines
end GlobalTheory.TwistTop
