-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.Hg_lact_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:48:25.005039+00:00
-- url     : https://prove2.me/submissions/7e2f820b-3f8b-464a-80b4-aaee1cc06c51

import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Theorems.hex_c6.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_mem_S
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.KU
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (FF : Set (V (nd X))) (bb : ℝ)
    {φ : Frame X.Ψ r → ℝ≥0∞} (hφΓ : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, φ (lact γ x) = φ x) {γ : GL (Fin r) E}
    (hγ : γ ∈ X.Γ) {z : V (nd X)} (hz : z ∈ OmF X x0) :
    Hg X x0 FF bb φ γ (lact γ (cpt X x0 z)) =
      FF.indicator (fun z => ENNReal.ofReal (kap X x0 bb (lact γ (cpt X x0 z))) * φ (cpt X x0 z)) z := by
  classical
  rw [Hg, Set.indicator_apply, Set.mem_preimage, lact_lact, inv_mul_cancel, lact_one, cpt_mem_S X ho,
    hφΓ γ hγ _ hz, Set.indicator_apply]
end ReciprocityTheory.ChartRestriction.G.AR.Up.KU
