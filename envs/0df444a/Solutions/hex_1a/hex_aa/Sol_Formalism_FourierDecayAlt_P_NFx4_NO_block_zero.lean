-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.block_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:33.897218+00:00
-- url     : https://prove2.me/submissions/ab5e1239-dd5a-4c79-8087-5f180f9a7a85

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_72.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_unique
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) {l : ℕ} {ρ ρ' : M.Ty P} (h : ¬ M.Up P l ρ ρ') :
    Pj d ρ' * d.SS l * Pj d ρ = 0 := by
  classical
  have hr := hRel.2.2.2.1 l (fun σ => if M.Up P l σ ρ' then 1 else 0) (fun τ => if τ = ρ' then 1 else 0) (by
    intro σ τ hστ
    by_cases hτ : τ = ρ'
    · subst hτ; simp [hστ]
    · have : ¬ M.Up P l σ ρ' := fun h' => hτ (NO.up_unique hστ h')
      simp [hτ, this])
  show (d.κ fun τ => if τ = ρ' then (1 : ℂ) else 0) * d.SS l * Pj d ρ = 0
  rw [hr, mul_assoc, kap_Pj]
  simp [h]
end Formalism.FourierDecayAlt.P.NFx4.NO
