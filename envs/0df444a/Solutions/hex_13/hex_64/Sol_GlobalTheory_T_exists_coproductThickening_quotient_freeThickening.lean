-- Prove2me | solution 1 for GlobalTheory.T.exists_coproductThickening_quotient_freeThickening
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:11:48.111561+00:00
-- url     : https://prove2.me/submissions/4eafca93-da63-4354-b629-05dee3c856fe

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningQuotientFreeThickening
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningQuotientFreeThickeningStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_3f.Thm_GlobalTheory_CopEx_exists_cop
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D) (n : ℕ) (U : AffOp D.X) (T : Thick D.κ D.t), IsLev T.δ (n + 1) → ⊤ ≤ (T.x ≫ D.i) ⁻¹ᵁ U.unop.1 → ∃ (F G : Thick D.κ D.t) (u : T ⟶ F) (q : F ⟶ G) (r : Λ.L.obj U ⟶ G), (KK D.κ D.t).QAt u ∧ IsLev F.δ (n + 1) ∧ Function.Surjective q.φ ∧ (∀ b, q.φ b ∈ G.J → b ∈ F.J) ∧ IsCop (n + 1) (u ≫ q) r := by
  first | exact @GlobalTheory.CopEx.exists_cop | exact GlobalTheory.CopEx.exists_cop | (intros; apply GlobalTheory.CopEx.exists_cop <;> assumption)
end _root_.GlobalTheory.T
