-- Prove2me | solution 1 for UpperTheory.schrodinger_functional_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:48.68562+00:00
-- url     : https://prove2.me/submissions/135aa37e-cdb1-483b-93f2-f4a680785b7d

import Mathlib
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZero
import Definitions.hex_f0.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_SchrodingerFunctionalEqZero
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_SchrIrred_eq_zero_of_schrF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace UpperTheory
theorem _root_.solution :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : V → V → ℝ),
        GlobalTheory.ArchUniq.IsPairing P → ∀ g : SchwartzMap V ℂ, g ≠ 0 → ∀ l : SchwartzMap V ℂ →L[ℂ] ℂ,
        (∀ (w : V × V) (f : SchwartzMap V ℂ), ⇑f = GlobalTheory.ArchUniq.schrF P w ⇑g → l f = 0) → l = 0 := by
  intro V _ _ _ P hP g hg l hl
  exact GlobalTheory.SchrIrred.eq_zero_of_schrF P hP l g hg hl
end UpperTheory
