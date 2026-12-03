-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC.leadM_anal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:08:48.627072+00:00
-- url     : https://prove2.me/submissions/e44bbeaa-5939-4dd7-a22a-113a41b7a917

import Definitions.hex_8c.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLC
import Definitions.hex_9c.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLD
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Theorems.hex_63.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_anal_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Asymptotics ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
theorem _root_.solution {r : ℕ} (X : Data E r) {Xa : ArchInM X} (Fl : FlatM X Xa) {δ : ℕ}
    (t : Fin δ → Frame X.Ψ r → ℂ) (ht : ∀ k, DifferentiableOn ℂ (t k) X.dom) (T d : ℕ)
    (cc : (Fin (nd X) → ℕ) → Fin δ → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    AnalyticAt ℂ (fun z => leadM X Fl.s Fl.w0 t T d cc (cpt X x z)) 0 := by
  unfold leadM monoM
  have hs : ∀ i, AnalyticAt ℂ (fun z => Fl.s i (cpt X x z)) 0 :=
    fun i => anal_loc X (Fl.s_van i).1.1.1.1 hx
  have hw := anal_loc X Fl.weightForm_vanishes.1.1.1.1 hx
  have hterm : ∀ (α : Fin (nd X) → ℕ) (k : Fin δ), AnalyticAt ℂ (fun z => cc α k *
      (∏ i, Fl.s i (cpt X x z) ^ α i) * Fl.w0 (cpt X x z) ^ (T - ∑ q, α q) * t k (cpt X x z)) 0 := by
    intro α k
    have hp : AnalyticAt ℂ (fun z => ∏ i, Fl.s i (cpt X x z) ^ α i) 0 :=
      Finset.analyticAt_fun_prod _ fun i _ => (hs i).pow _
    exact ((analyticAt_const.mul hp).mul (hw.pow _)).mul (anal_loc X (ht k) hx)
  have hk : ∀ α : Fin (nd X) → ℕ, AnalyticAt ℂ (fun z => ∑ k, cc α k *
      (∏ i, Fl.s i (cpt X x z) ^ α i) * Fl.w0 (cpt X x z) ^ (T - ∑ q, α q) * t k (cpt X x z)) 0 :=
    fun α => Finset.analyticAt_fun_sum _ fun k _ => hterm α k
  exact Finset.analyticAt_fun_sum _ fun α _ => hk α
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
