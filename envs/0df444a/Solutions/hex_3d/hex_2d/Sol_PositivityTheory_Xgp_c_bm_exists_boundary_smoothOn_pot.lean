-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.smoothOn_pot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:50:51.976939+00:00
-- url     : https://prove2.me/submissions/526b369c-27f5-4770-bfe0-6f718df4b026

import Mathlib
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
import Theorems.hex_27.hex_f3.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_contDiff_nd
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder ContDiff
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {V : Set X} {ι' : Type} [Fintype ι'] (f : ι' → X → ℂ) (hf : ∀ j, A.HoloOn V (f j))
    (g : X → (Σ k, J k) → ℂ) (hg : ∀ p, A.HoloOn V (fun y => g y p)) (a : ι' → K → ℕ)
    (hnd : ∀ y ∈ V, ∀ j, 0 < nd (a j) (g y)) (hpos : ∀ y ∈ V, 0 < ∑ j, ‖f j y‖ ^ 2 / nd (a j) (g y)) (c : ℝ) :
    A.SmoothOn V (fun y => c - (1 / 2) * Real.log (∑ j, ‖f j y‖ ^ 2 / nd (a j) (g y))) := by
  intro ch t ht
  apply ContDiffAt.contDiffWithinAt
  have h1 : ∀ j, ContDiffAt ℝ ∞ (fun s => ‖f j ((A.chart ch).symm s)‖ ^ 2) t := fun j =>
    (contDiff_norm_sq ℝ).contDiffAt.comp t (((hf j ch t ht).contDiffAt).restrict_scalars ℝ)
  have h2 : ContDiffAt ℝ ∞ (fun s => g ((A.chart ch).symm s)) t :=
    contDiffAt_pi.2 fun p => ((hg p ch t ht).contDiffAt).restrict_scalars ℝ
  have h3 : ∀ j, ContDiffAt ℝ ∞ (fun s => nd (a j) (g ((A.chart ch).symm s))) t := fun j =>
    (contDiff_nd (a j)).contDiffAt.comp t h2
  have hsum : ContDiffAt ℝ ∞ (fun s => ∑ j, ‖f j ((A.chart ch).symm s)‖ ^ 2 / nd (a j) (g ((A.chart ch).symm s))) t :=
    ContDiffAt.sum fun j _ => (h1 j).div (h3 j) (ne_of_gt (hnd _ ht.2 j))
  exact contDiffAt_const.sub (contDiffAt_const.mul (hsum.log (ne_of_gt (hpos _ ht.2))))
end PositivityTheory.Xgp.c_bm_exists_boundary
