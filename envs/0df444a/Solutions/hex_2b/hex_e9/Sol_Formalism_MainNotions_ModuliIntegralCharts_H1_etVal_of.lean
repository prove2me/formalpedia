-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.etVal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:44:23.874679+00:00
-- url     : https://prove2.me/submissions/2cff7a1a-f3e9-4098-a9c0-0a306b69fecf

import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EtValLink
import Theorems.hex_ca.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_coe_sum_ereal
import Theorems.hex_5b.hex_e0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_EtFactor_phiF_le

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
attribute [instance] EtFactor.cr EtFactor.dom EtFactor.dvr EtFactor.modX EtFactor.fF EtFactor.aF
variable {D : Formalism.BasicNotions.D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution {E : Type} [Field E] [NumberField E] {cj : E → E}
    (hcj : ∀ c : 𝓞 E, ∃ c' : 𝓞 E, (c' : E) = cj c) (w₀ : 𝓞 E) (hw : (w₀ : E) + cj w₀ = 1)
    (hP : ETPointStatement) (X : WeightAlgebra.PJ D B P j) (i : ℕ)
    (η : B.Cusp j (WeightAlgebra.wscalar D j (WeightAlgebra.g0 D * i) (by unfold WeightAlgebra.g0; exact ⟨5 ^ 4 * D.R.r * i, by ring⟩)))
    (hF : EtFormAtSt E cj X i η) : EtVal X i η := by
  intro la y
  obtain ⟨N, fac, κ, hκ, hv, hφ⟩ := hF la y
  have h2 : ((∑ k, (fac k).phiF : ℝ) : EReal) ≤ ∑ k, (fac k).sumV := by
    rw [coe_sum_ereal]
    exact Finset.sum_le_sum fun k _ => (fac k).phiF_le hcj w₀ hw hP
  have h3 : ((κ * ∑ k, (fac k).phiF : ℝ) : EReal) ≤ (κ : EReal) * ∑ k, (fac k).sumV := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 hκ)
  calc ((2 * i * X.phiC la y : ℝ) : EReal) ≤ ((κ * ∑ k, (fac k).phiF : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hφ
    _ ≤ _ := h3
    _ ≤ _ := hv
end Formalism.MainNotions.ModuliIntegralCharts.H1
