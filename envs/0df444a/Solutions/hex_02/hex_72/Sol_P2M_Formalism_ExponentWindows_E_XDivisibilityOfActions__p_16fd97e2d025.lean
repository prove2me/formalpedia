-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:25.765179+00:00
-- url     : https://prove2.me/submissions/404be15f-691d-4bad-ac0f-a98e33f7d9d8

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_0e.hex_16.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_itX
import Theorems.hex_3e.hex_70.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_add
import Theorems.hex_fd.hex_87.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_eq
import Theorems.hex_b9.hex_ed.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_mul
import Theorems.hex_25.hex_63.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_alg_C
import Theorems.hex_86.hex_44.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___it_3aa1791f5cf6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (B : Base O) (h3 : B.E3) (h4 : B.E4) (s : ℕ) :
    ∃ a : PowerSeries O, B.γ (B.p s) = B.p s * (1 + X * a) := by
  obtain ⟨e, he⟩ := h4
  have hq : B.γ B.q = B.q * (1 + (e : PowerSeries O) * X) := by
    have : B.γ B.q = B.γ X + C (B.ℓ : O) := by
      simp only [Base.q]
      rw [map_add, alg_C]
    rw [this, he]
    simp only [Base.q]
    ring
  obtain ⟨t, ht⟩ := X_dvd_itX B h3 s
  refine ⟨(⇑B.φ)^[s] (e : PowerSeries O) * t, ?_⟩
  simp only [Base.p]
  rw [γ_it, hq, it_mul, it_add, it_mul, ht, it_eq, map_one]
  ring
end Formalism.ExponentWindows.E.XDivisibilityOfActions
