-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.ae_eq_zero_of_perpItoIntegrals_augFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:37:40.2638+00:00
-- url     : https://prove2.me/submissions/91d52301-5ca7-486d-b481-3176f85691fe

import Definitions.hex_d3.hex_b9.Def_LevyStochCalc_Brownian_PRPBrownian_F000
import Definitions.hex_e2.hex_d6.Def_SourceProof_947c94e08f8784ad6039b2d1
import Theorems.hex_dd.hex_0b.Thm_LevyStochCalc_Brownian_Multidim_MultidimBrownianMotion_isBrownianFiltration_natural
namespace LevyStochCalc.Brownian.Ito
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
theorem _root_.solution (W : Multidim.MultidimBrownianMotion P d)
    {Z : Ω → ℂ} (hZ2 : MemLp Z 2 P)
    (hperp : ∀ i, PerpItoIntegrals (W.W i) (augFiltration W.naturalFiltration P)
      (isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i)) Z)
    (hZ0 : ∫ ω, Z ω ∂P = 0) {T : ℝ} (hT : 0 ≤ T)
    (hZT : StronglyMeasurable[augFiltration W.naturalFiltration P T] Z) :
    Z =ᵐ[P] 0 := by
  have hfeq : (augFiltration W.naturalFiltration P) T
      = Probability.aug (W.naturalFiltration T) ‹MeasurableSpace Ω› P := by
    change Probability.aug (W.naturalFiltration (max T 0)) ‹MeasurableSpace Ω› P = _
    rw [max_eq_left hT]
  rw [hfeq] at hZT
  obtain ⟨Y, hYm, hYae⟩ := Probability.aestronglyMeasurable_of_stronglyMeasurable_aug hZT
  have hYmeas : Measurable Y := (hYm.mono (W.naturalFiltration.le T)).measurable
  have hY2 : MemLp Y 2 P := hZ2.ae_eq hYae
  have hY0 : ∫ ω, Y ω ∂P = 0 := by rw [← integral_congr_ae hYae]; exact hZ0
  have hYperp : ∀ i, PerpItoIntegrals (W.W i) (augFiltration W.naturalFiltration P)
      (isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i)) Y := by
    intro i
    constructor
    intro K hm hp hq t ht
    refine Eq.trans (integral_congr_ae ?_) ((hperp i).perp K hm hp hq t ht)
    filter_upwards [hYae] with ω hω
    rw [hω]
  refine Filter.EventuallyEq.trans hYae ?_
  refine ae_eq_zero_of_perpItoIntegrals W (augFiltration W.naturalFiltration P)
    (fun i => isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i))
    (fun hc => isBrownianFiltration_augFiltration (W.isBrownianFiltration_combineBM hc))
    (fun t ht => le_of_eq (augFiltration_of_nonpos W.naturalFiltration P ht).symm)
    (fun s hs h0 => measurableSet_augFiltration_of_null W.naturalFiltration P hs h0)
    hYmeas hY2 hYperp hY0 (T := T) hYm
end LevyStochCalc.Brownian.Ito
