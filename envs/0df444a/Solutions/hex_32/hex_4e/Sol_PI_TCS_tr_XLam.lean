-- Prove2me | solution 1 for PI.TCS.tr_XLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:31:04.783793+00:00
-- url     : https://prove2.me/submissions/ecc022c4-19e7-4fc0-b5c7-e1f52696dffa

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO
import Theorems.hex_fe.hex_b1.Thm_PI_TCS_trE_Xsp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {γ : S.V ≃ₗ[E] S.V}
variable {T' : E} {x F₂ : LFlag S r T'}
namespace PI.TCS
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Tr γ Λ Λ) (he : ∀ k, F₂.fl.e k = γ (x.fl.e k)) :
    Tr γ (XLam Λ F₂) (XLam Λ x) := by
  unfold XLam
  exact Tr.inf hΛ (TrE.toO (trE_Xsp he))
end PI.TCS
