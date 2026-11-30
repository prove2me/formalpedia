-- Prove2me | solution 1 for PI.NRL.actsBy_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:46.20093+00:00
-- url     : https://prove2.me/submissions/18fbdda4-928c-453c-a366-d696493844ad

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Theorems.hex_de.hex_d4.Thm_PI_NRL_actsBy_frameAct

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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
namespace PI.NRL
theorem _root_.solution {n : ℕ} {φ ψ : S.V ≃ₗ[E] S.V} {f : Fin n → S.V} {M N : Matrix (Fin n) (Fin n) (𝓞 E)}
    (h1 : ActsBy φ f M) (h2 : ActsBy ψ f N) : ActsBy (φ * ψ) f (M * N) := by
  intro b
  show φ (ψ (f b)) = _
  rw [h2 b, actsBy_frameAct h1 N b]
end PI.NRL
