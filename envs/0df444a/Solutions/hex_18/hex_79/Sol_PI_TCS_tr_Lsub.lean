-- Prove2me | solution 1 for PI.TCS.tr_Lsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:56.159598+00:00
-- url     : https://prove2.me/submissions/50abfe95-6005-45c1-9f27-d38b2b3fcedd

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_63.hex_11.Thm_PI_TCS_Tr_sup
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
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
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Tr γ Λ Λ) (he : ∀ k, F₂.fl.e k = γ (x.fl.e k))
    (hiso : ∀ a b, S.hT (γ a) (γ b) = S.hT a b) : Tr γ (Lsub Λ F₂) (Lsub Λ x) := by
  have hX := trE_Xsp he
  have hO := TrE.toO (TrE.perp hX hiso)
  unfold Lsub Lrep
  exact Tr.inf (Tr.sup (Tr.inf hΛ hO) (TrE.toO hX)) hO
end PI.TCS
