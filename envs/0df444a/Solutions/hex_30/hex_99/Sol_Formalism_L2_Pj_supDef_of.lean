-- Prove2me | solution 1 for Formalism.L2.Pj.supDef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:07.751974+00:00
-- url     : https://prove2.me/submissions/8e224387-0d55-4bc9-bc26-47bcbfba91f7

import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Theorems.hex_ce.hex_fa.Thm_Formalism_L2_Pj_eq_zero_of_pnorm_dom
import Theorems.hex_c0.hex_8c.Thm_Formalism_L2_Pj_supE_cusp_ne_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open scoped TensorProduct
open MeasureTheory
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace Formalism.L2.Pj
theorem _root_.solution (h : RdDomInj Xo c U) : SupDef Xo c U := by
  intro a n hd σ hσ f hf h0
  refine h a n hd σ hσ f hf fun k x hx => ?_
  have hfin := supE_cusp_ne_top hσ hf
  have hE : supE (U σ).X (laU (U σ) a n) (rdU (U σ) f) = 0 := by
    unfold supN at h0
    rcases ENNReal.toReal_eq_zero_iff _ |>.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hfin
  have hle := le_iSup (fun p : FPt (U σ).X => ENNReal.ofReal (((U σ).X p.1).pnorm (laU (U σ) a n p.1)
    (rdU (U σ) f p.1) p.2)) ⟨k, ⟨x, hx⟩⟩
  have hle' : ENNReal.ofReal (((U σ).X k).pnorm (laU (U σ) a n k) (rdU (U σ) f k) x) ≤ 0 := by
    have : supE (U σ).X (laU (U σ) a n) (rdU (U σ) f) = ⨆ p : FPt (U σ).X,
        ENNReal.ofReal (((U σ).X p.1).pnorm (laU (U σ) a n p.1) (rdU (U σ) f p.1) p.2) := rfl
    rw [← this, hE] at hle
    exact hle
  have hp : ((U σ).X k).pnorm (laU (U σ) a n k) (rdU (U σ) f k) x = 0 := by
    refine le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm hle' zero_le)) ?_
    unfold Data.pnorm
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _)
  exact eq_zero_of_pnorm_dom _ _ _ x hx hp
end Formalism.L2.Pj
