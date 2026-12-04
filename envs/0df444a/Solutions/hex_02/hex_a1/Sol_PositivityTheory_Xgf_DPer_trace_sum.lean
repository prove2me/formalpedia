-- Prove2me | solution 1 for PositivityTheory.Xgf.DPer.trace_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:59.544486+00:00
-- url     : https://prove2.me/submissions/f557694d-530b-4bcc-bcc3-b97a041c1db3

import Definitions.hex_af.hex_2d.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_HermSplit
import Definitions.hex_6b.hex_12.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ImIMulDivSq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace PositivityTheory.Xgf.DPer
theorem _root_.solution (A : E) : (((Algebra.trace ℚ E A : ℚ) : ℝ) : ℂ) = ∑ σ : E →+* ℂ, σ A := by
  rw [Complex.ofReal_ratCast,
    show ((Algebra.trace ℚ E A : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ E A) from (eq_ratCast _ _).symm,
    trace_eq_sum_embeddings]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom (R := E) (S := ℂ)).symm _ _ (fun σ => rfl)
end PositivityTheory.Xgf.DPer
