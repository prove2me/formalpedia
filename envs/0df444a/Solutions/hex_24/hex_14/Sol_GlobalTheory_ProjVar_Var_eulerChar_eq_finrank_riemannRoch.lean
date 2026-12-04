-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.eulerChar_eq_finrank_riemannRoch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:07:27.89139+00:00
-- url     : https://prove2.me/submissions/59c7f3bd-6f17-4ddf-a529-c07d0bd4533a

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_c3.hex_53.Thm_GlobalTheory_ProjVar_Var_hdim_eq_zero_iff
import Theorems.hex_21.hex_18.Thm_GlobalTheory_hdim_eq_zero_iff
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_hdim_zero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {Δ : Y.Dv} (h : ∀ i, 0 < i → Y.hdim i Δ = 0) :
    Y.chi Δ = Module.finrank F (Y.H0 Δ) :=
  (chi_eq_hdim_zero F fun i hi => (Y.hdim_eq_zero_iff i Δ).1 (h i hi)).trans
    (congrArg _ (Y.hdim_zero Δ))
end GlobalTheory.ProjVar.Var
