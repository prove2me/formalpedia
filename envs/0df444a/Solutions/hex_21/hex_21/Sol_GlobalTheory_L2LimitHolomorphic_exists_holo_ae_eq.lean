-- Prove2me | solution 1 for GlobalTheory.L2LimitHolomorphic.exists_holo_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:05.62717+00:00
-- url     : https://prove2.me/submissions/8d579f79-642c-49c4-99d9-23f913f7504a

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_a8.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegBall
import Definitions.hex_59.hex_08.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeak
import Definitions.hex_e5.hex_08.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtWeak
import Definitions.hex_53.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloAeEq
import Theorems.hex_23.hex_d0.Thm_GlobalTheory_L2LimitHolomorphic_integrableOn_of_limit
import Theorems.hex_99.hex_31.Thm_GlobalTheory_L2LimitHolomorphic_integral_mul_eq_zero
import Theorems.hex_cc.hex_92.Thm_GlobalTheory_L2LimitHolomorphic_tsupport_dbarDir_subset
import Theorems.hex_e0.hex_39.Thm_ReciprocityTheory_L2DbarEstimates_C_dbarDir_continuous_hasCompactSupport
import Theorems.hex_a2.hex_96.Thm_ReciprocityTheory_L2DbarEstimates_C_holoWeak
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.L2LimitHolomorphic
open Set
variable {n : ℕ}
namespace GlobalTheory.L2LimitHolomorphic
theorem _root_.solution : ∀ (n : ℕ) (W : Set (V n)) (ρ : V n → ℝ) (u : ℕ → V n → ℂ) (f : V n → ℂ), IsOpen W → ContinuousOn ρ W → (∀ v ∈ W, 0 < ρ v) → (∀ m, DifferentiableOn ℂ (u m) W) → AEMeasurable f (volume.restrict W) → Tendsto (fun m => ∫⁻ v in W, ENNReal.ofReal (‖f v - u m v‖ ^ 2 * ρ v)) atTop (𝓝 0) → ∃ g : V n → ℂ, DifferentiableOn ℂ g W ∧ g =ᵐ[volume.restrict W] f := by
  intro n W ρ u f hW hρ hpos hu hf hlim
  have hwh : C.WeakHolo W f := by
    refine ⟨(locallyIntegrableOn_iff hW.isLocallyClosed).2 fun K hKW hK =>
      integrableOn_of_limit hρ hpos hu hf hlim hK hKW, ?_⟩
    intro g hg w
    obtain ⟨hhc, hhs⟩ := C.dbarDir_continuous_hasCompactSupport hg.1 hg.2.1 w
    exact integral_mul_eq_zero hW hρ hpos hu hf hlim hhc hhs
      ((tsupport_dbarDir_subset g w).trans hg.2.2)
      (fun m => (C.holoWeak n W (u m) hW (hu m)).2 g hg w)
  obtain ⟨U, hU, hfU⟩ := C.reg n W f hW hwh
  exact ⟨U, hU, hfU.symm⟩
end GlobalTheory.L2LimitHolomorphic
