-- Prove2me | solution 1 for PI.VolStabSW.ev_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:16.27703+00:00
-- url     : https://prove2.me/submissions/3ff1f8b5-d240-471f-b393-dafa8ee70f0f

import Mathlib
import Definitions.hex_22.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnifVSpec
import Definitions.hex_07.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntRes
import Theorems.hex_2f.hex_e6.Thm_PI_VolStabSW_ev_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace PI.VolStabSW
theorem _root_.solution {x : F} (hx : x ≠ 0) : ∀ᶠ v in cofinite,
    Valued.v (algebraMap F (Fv F v) x) = 1 := by
  filter_upwards [ev_int x, ev_int x⁻¹] with w h1 h2
  have h1' : Valued.v (algebraMap F (Fv F w) x) ≤ 1 := h1
  have h2' : Valued.v (algebraMap F (Fv F w) x⁻¹) ≤ 1 := h2
  have hm : Valued.v (algebraMap F (Fv F w) x) * Valued.v (algebraMap F (Fv F w) x⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, Valuation.map_one]
  refine le_antisymm h1' ?_
  by_contra hlt
  push_neg at hlt
  have h3 : Valued.v (algebraMap F (Fv F w) x) * Valued.v (algebraMap F (Fv F w) x⁻¹) ≤
      Valued.v (algebraMap F (Fv F w) x) * 1 := by gcongr
  rw [hm, mul_one] at h3
  exact absurd h3 (not_le.mpr hlt)
end PI.VolStabSW
