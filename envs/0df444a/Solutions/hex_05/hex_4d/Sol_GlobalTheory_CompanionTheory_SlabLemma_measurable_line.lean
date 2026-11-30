-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SlabLemma.measurable_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:03:39.838906+00:00
-- url     : https://prove2.me/submissions/c01dbc2f-c4f3-45a5-8b51-0bbfe5d8480f

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SlabStatement
import Theorems.hex_78.hex_0c.Thm_GlobalTheory_CompanionTheory_SlabLemma_measurable_wt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabLemma
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace GlobalTheory.CompanionTheory.SlabLemma
theorem _root_.solution {F : G → ℝ≥0∞} {a : ℝ → G} (c : ℝ) (hF : Measurable F) (ha : Measurable a) :
    Measurable (line F a c) := by
  have hm : Measurable fun q : (G × G) × ℝ => F (q.1.1 * q.1.2 * a q.2) * wt c q.2 :=
    (hF.comp ((measurable_fst.fst.mul measurable_fst.snd).mul (ha.comp measurable_snd))).mul
      ((measurable_wt c).comp measurable_snd)
  exact hm.lintegral_prod_right'
end GlobalTheory.CompanionTheory.SlabLemma
