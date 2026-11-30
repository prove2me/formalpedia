-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.piR_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:33.857272+00:00
-- url     : https://prove2.me/submissions/84195355-f7a9-4260-a06d-9e6a2c593739

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {σ : Type} (S : UniformizedDVR p O) (Y : MvPolynomial σ O)
    (h : MvPolynomial.map (IsLocalRing.residue O) Y = 0) : ∃ T, Y = C S.w * T := by
  have : C S.w ∣ Y := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro m
    have h1 : IsLocalRing.residue O (Y.coeff m) = 0 := by rw [← coeff_map, h, coeff_zero]
    rw [IsLocalRing.residue_eq_zero_iff, S.w_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
    exact h1
  exact this
end Formalism.MainNotions.LemmaBAlt
